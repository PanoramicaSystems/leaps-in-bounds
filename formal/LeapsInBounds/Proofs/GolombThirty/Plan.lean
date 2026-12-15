module
public meta import Std

/-!
Guide selection runs only during elaboration. The kernel checker must validate
every choice, cover every live site and reject truncated plans independently.
-/
public meta section
namespace LeapsInBounds.Proofs.GolombThirty.Plan

private structure State where
  m : Nat
  r : Nat
  s : Nat
  d : Nat
  ban : Nat
  even : Nat
  odd : Nat

/-- Keep the halves of even and odd marks separate to compute midpoints in one shift. -/
private def add (t : State) (v : Nat) : State :=
  let h := v / 2
  let e := v % 2 == 0
  ⟨t.m ||| (1 <<< v), t.r ||| (1 <<< (630-v)),
    t.s ||| (t.m <<< v) ||| (1 <<< (2*v)),
    t.d ||| (t.m <<< (630-v)) ||| (t.r <<< v),
    t.ban ||| (t.s >>> v) ||| (t.d >>> (630-v)) ||| ((t.r <<< (2*v)) >>> 630)
      ||| (1 <<< v) ||| (if e then t.even <<< h else t.odd <<< (h+1)),
    (if e then t.even ||| (1 <<< h) else t.even),
    (if e then t.odd else t.odd ||| (1 <<< h))⟩

private structure Row where
  i : Nat
  lo : Nat
  mask : Nat
  deriving Inhabited

private def sites (ban : Nat) (r : Row) : Nat :=
  r.mask ^^^ ((ban >>> r.lo) &&& r.mask)

/-- All 20 scanned intervals have at most 31 positions. -/
private def count (x : Nat) : Nat :=
  let y := x - ((x >>> 1) &&& 0x55555555)
  let z := (y &&& 0x33333333) + ((y >>> 2) &&& 0x33333333)
  let a := (z + (z >>> 4)) &&& 0x0f0f0f0f
  let b := a + (a >>> 8)
  (b + (b >>> 16)) &&& 63

private def cost (t : State) (rs : List Row) (skip : Nat) : Nat := Id.run do
  let mut a := 32
  let mut b := 32
  let mut c := 32
  for r in rs do
    if r.i == skip then continue
    let m := sites t.ban r
    if m == 0 then return 1
    let k := count m
    if k < a then
      c := b
      b := a
      a := k
    else if k < b then
      c := b
      b := k
    else if k < c then c := k
  return 1+a*b*c

/-- Try all rows within two sites of the minimum domain size. Ties favor
the earliest row. A singleton is used immediately unless some row is empty. -/
private def choose (t : State) (rs : List Row) (first : Nat) : Row := Id.run do
  let mut best := 99
  let mut row := default
  for r in rs do
    if first == r.i then return r
    let n := count (sites t.ban r)
    if n == 0 then return r
    if n < best then
      best := n
      row := r
  if best < 2 then return row
  let mut limit := 1 <<< 30
  for r in rs do
    let mut m := sites t.ban r
    if count m > best + 2 then continue
    let mut score := 0
    while m != 0 && score < limit do
      let v := r.lo + m.log2
      m := m ^^^ (1 <<< m.log2)
      score := score + cost (add t v) rs r.i
    if score < limit then
      row := r
      limit := score
    if limit == best then break
  return row

private partial def visit (t : State) (rs : List Row) (first : Nat)
    (out : ByteArray) : ByteArray := Id.run do
  if rs.isEmpty then return out
  let r := choose t rs first
  let mut m := sites t.ban r
  let mut data := (out.push r.i.toUInt8).push (count m).toUInt8
  if m == 0 then return data
  let mut vs := #[]
  while m != 0 do
    let bit := m.log2
    let v := r.lo + bit
    m := m ^^^ (1 <<< bit)
    data := (data.push v.toUInt8).push (v >>> 8).toUInt8
    vs := vs.push v
  let rest := rs.filter (·.i != r.i)
  for v in vs do
    data := visit (add t v) rest 0 data
  return data

/-- Preorder bytes: row, number of sites, sites (descending, two bytes
little endian each), then their subtrees in the same order. A nonzero
`first` specifies the root row, overriding the ordinary heuristic. -/
def generate (a b first : Nat) (box : Array (Nat × Nat)) : ByteArray := Id.run do
  let t := [630,628,623,615,10,4,1,0,b,a].foldl add ⟨0,0,0,0,0,0,0⟩
  let mut rs := #[]
  for i in [4:26] do
    if i == 7 || i == 22 then continue
    let (l,h) := box[i]!
    rs := rs.push (Row.mk i l ((1 <<< (h-l+1))-1))
  return visit t rs.toList first ByteArray.empty

end LeapsInBounds.Proofs.GolombThirty.Plan
