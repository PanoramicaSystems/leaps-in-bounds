module
public import LeapsInBounds.Proofs.GolombThirty.HardCheck

/-!
Bit masks for word-parallel shifts in a collision proof. Bits always witness actual
relations among previously inserted marks. One-sided invariants suffice since
overlooking a collision can only force the checker to do more work.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Board

abbrev Idx := Fin 30

structure State where
  marks : Nat
  reflected : Nat
  sums : Nat
  differences : Nat
  forbidden : Nat

def empty : State := ⟨0,0,0,0,0⟩

/-- The two shifts for differences implement 630 + (u-v) and 630 + (v-u).
Triples involving v contribute S-v, v+D, and 2v-M. -/
def put (s : State) (v : Nat) : State :=
  ⟨s.marks ||| (1 <<< v),
   s.reflected ||| (1 <<< (630-v)),
   s.sums ||| (s.marks <<< v) ||| (1 <<< (v+v)),
   s.differences ||| (s.marks <<< (630-v)) ||| (s.reflected <<< v),
   s.forbidden ||| (s.sums >>> v) ||| (s.differences >>> (630-v)) |||
     ((s.reflected <<< (v+v)) >>> 630)⟩

structure Valid (x : Idx → Int) (p : List Idx) (s : State) : Prop where
  marks : ∀ n : Nat, s.marks.testBit n → ∃ i ∈ p, x i = n
  reflected : ∀ n : Nat, s.reflected.testBit n → ∃ i ∈ p, x i + n = 630
  sums : ∀ n : Nat, s.sums.testBit n → ∃ i ∈ p, ∃ j ∈ p, x i + x j = n
  differences : ∀ n : Nat, s.differences.testBit n →
    ∃ i ∈ p, ∃ j ∈ p, x i + 630 = x j + n
  forbidden : ∀ n : Nat, s.forbidden.testBit n →
    ∃ i ∈ p, ∃ j ∈ p, ∃ k ∈ p, x i + x j = x k + n

variable {x : Idx → Int} {p : List Idx} {s : State}

theorem empty_valid (x : Idx → Int) : Valid x [] empty := by
  constructor <;> simp [empty]

theorem put_valid (hs : Valid x p s) (a : Idx) (v : Nat)
    (hv : x a = v) (hle : v ≤ 630) : Valid x (a::p) (put s v) := by
  have here := List.mem_cons_self (a := a) (l := p)
  have there {i : Idx} (h : i ∈ p) : i ∈ a::p := List.mem_cons_of_mem _ h
  constructor <;> intro n hn <;>
    simp only [put, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hn
  · rcases hn with h | h
    · obtain ⟨i,hi,eq⟩ := hs.marks _ h
      exact ⟨i,there hi,eq⟩
    · exact ⟨a,here,by omega⟩
  · rcases hn with h | h
    · obtain ⟨i,hi,eq⟩ := hs.reflected _ h
      exact ⟨i,there hi,eq⟩
    · exact ⟨a,here,by omega⟩
  · rcases hn with (h | ⟨_,h⟩) | h
    · obtain ⟨i,hi,j,hj,eq⟩ := hs.sums _ h
      exact ⟨i,there hi,j,there hj,eq⟩
    · obtain ⟨i,hi,eq⟩ := hs.marks _ h
      exact ⟨i,there hi,a,here,by omega⟩
    · exact ⟨a,here,a,here,by omega⟩
  · rcases hn with (h | ⟨_,h⟩) | ⟨_,h⟩
    · obtain ⟨i,hi,j,hj,eq⟩ := hs.differences _ h
      exact ⟨i,there hi,j,there hj,eq⟩
    · obtain ⟨i,hi,eq⟩ := hs.marks _ h
      exact ⟨i,there hi,a,here,by omega⟩
    · obtain ⟨i,hi,eq⟩ := hs.reflected _ h
      exact ⟨a,here,i,there hi,by omega⟩
  · rcases hn with ((h | h) | h) | ⟨_,h⟩
    · obtain ⟨i,hi,j,hj,k,hk,eq⟩ := hs.forbidden _ h
      exact ⟨i,there hi,j,there hj,k,there hk,eq⟩
    · obtain ⟨i,hi,j,hj,eq⟩ := hs.sums _ h
      exact ⟨i,there hi,j,there hj,a,here,by omega⟩
    · obtain ⟨i,hi,j,hj,eq⟩ := hs.differences _ h
      exact ⟨i,there hi,a,here,j,there hj,by omega⟩
    · obtain ⟨i,hi,eq⟩ := hs.reflected _ h
      exact ⟨a,here,a,here,i,there hi,by omega⟩

theorem sidon (hx : Proper x) (i j k l : Idx)
    (he : x i + x j = x k + x l) : l = i ∨ l = j := by
  rcases lt_trichotomy i l with h | h | h
  · have h' : k < j := hx.mono.lt_iff_lt.mp (by have := hx.mono h; omega)
    exact Or.inr (hx.unique i l k j h h' (by omega)).2
  · exact Or.inl h.symm
  · have h' : j < k := hx.mono.lt_iff_lt.mp (by have := hx.mono h; omega)
    exact Or.inr (hx.unique l i j k h h' (by omega)).1

theorem live (hx : Proper x) (hs : Valid x p s) {a : Idx}
    (ha : a ∉ p) {v : Nat} (hv : x a = v) :
    s.forbidden.testBit v = false ∧ s.sums.testBit (v+v) = false := by
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro h
  · obtain ⟨i,hi,j,hj,k,_,he⟩ := hs.forbidden _ h
    rcases sidon hx i j k a (by omega) with rfl | rfl
    · exact ha hi
    · exact ha hj
  · obtain ⟨i,hi,j,hj,he⟩ := hs.sums _ h
    rcases sidon hx i j a a (by omega) with rfl | rfl
    · exact ha hi
    · exact ha hj

/-- Remove all already forbidden sites from an interval of candidate marks.
The separate doubled-mark test is done only for sites still in this mask. -/
def candidates (s : State) (b : Int × Int) : Nat :=
  let mask := (2 ^ (b.2 - b.1 + 1).toNat - 1) <<< b.1.toNat
  mask ^^^ (mask &&& s.forbidden)

theorem candidate_bit {b : Int × Int} {v : Nat}
    (hlo : b.1 ≤ v) (hhi : (v : Int) ≤ b.2)
    (hlive : s.forbidden.testBit v = false) :
    (candidates s b).testBit v = true := by
  simp only [candidates, Nat.testBit_xor, Nat.testBit_and, hlive, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_false, Bool.xor_false, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- A fixed-depth bit search covers a 32-site interval, sufficient for Hard.box interiors.
Soundness does not rely on optimal bit selection. -/
def top (base m : Nat) : Nat :=
  let a := bif Nat.ble 65536 (Nat.shiftRight m base) then Nat.add base 16 else base
  let b := bif Nat.ble 256 (Nat.shiftRight m a) then Nat.add a 8 else a
  let c := bif Nat.ble 16 (Nat.shiftRight m b) then Nat.add b 4 else b
  let d := bif Nat.ble 4 (Nat.shiftRight m c) then Nat.add c 2 else c
  bif Nat.ble 2 (Nat.shiftRight m d) then Nat.add d 1 else d

/-- Visit the indicated sites, highest bit first. The accumulator is the suffix
of a packed branch guide. Zero always denotes failure. If the scan runs out of
fuel with any bit still present it must fail. -/
def scan (base : Nat) (step : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, m, g => if m == 0 then g else 0
  | fuel+1, m, g =>
    if m == 0 then g else
    let v := (top base m)
    let g' := step v g
    if g' == 0 then 0 else scan base step fuel (m ^^^ (1 <<< v)) g'

theorem scan_hit {base : Nat} {step : Nat → Nat → Nat} {fuel m g v : Nat}
    (h : scan base step fuel m g ≠ 0) (hv : m.testBit v = true) :
    ∃ g', step v g' ≠ 0 := by
  induction fuel generalizing m g with
  | zero =>
    by_cases e : m = 0
    · simp [e] at hv
    · simp [scan,e] at h
  | succ fuel ih =>
    have ne : m ≠ 0 := by intro e; simp [e] at hv
    simp only [scan, beq_iff_eq, ne, ↓reduceIte] at h
    by_cases hg : step (top base m) g = 0
    · simp [hg] at h
    simp only [hg, ↓reduceIte] at h
    by_cases eq : v = (top base m)
    · exact ⟨g,eq.symm ▸ hg⟩
    apply ih h
    rw [Nat.testBit_xor, hv, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (Ne.symm eq)]
    rfl

/-- Preorder, one 5-bit mark index in the low bits at a time, followed by a
single high sentinel bit. An empty domain still takes one instruction. -/
def visit (b : Search.Box) : Nat → State → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, t, seen, g =>
    let i := (g % 32) % 30
    if g ≤ 1 ∨ seen.testBit i = true then 0 else
    scan (b ⟨i, Nat.mod_lt _ (by decide)⟩).1.toNat (fun v code =>
        if t.sums.testBit (v+v) then code else
        visit b fuel (put t v) (seen ||| (1 <<< i)) code)
      32 (candidates t (b ⟨i, Nat.mod_lt _ (by decide)⟩)) (g >>> 5)

def Seen (p : List Idx) (bits : Nat) : Prop :=
  ∀ i ∈ p, bits.testBit i.val = true

theorem visit_sound {b : Search.Box} {fuel seen g : Nat}
    (hx : Proper x) (hb : Search.Within x b)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630)
    (hs : Valid x p s) (hv : Seen p seen) (h : visit b fuel s seen g ≠ 0) : False := by
  induction fuel generalizing p s seen g with
  | zero => simp [visit] at h
  | succ fuel ih =>
    let i : Idx := ⟨(g % 32) % 30, Nat.mod_lt _ (by decide)⟩
    let v := (x i).toNat
    have he : x i = v := by have := hl i; dsimp [v]; omega
    have hle : v ≤ 630 := by have := hh i; omega
    simp only [visit] at h
    split at h
    · exact h rfl
    next hguard =>
      have hi : i ∉ p := fun hip => hguard (Or.inr (hv _ hip))
      obtain ⟨h1,h2⟩ := live hx hs hi he
      have hmem := candidate_bit (s := s) (b := b i) (v := v)
        (by rw [← he]; exact (hb i).1) (by rw [← he]; exact (hb i).2) h1
      obtain ⟨code,hcode⟩ := scan_hit h hmem
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcode
      refine ih (put_valid hs i v he hle) ?_ hcode
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [i]
      · simp [hv k hk]

def seed : Limits → State
  | [] => empty
  | (_,v)::ps => put (seed ps) v.toNat

def used : Limits → Nat
  | [] => 0
  | (i,_)::ps => used ps ||| (1 <<< i.val)

theorem seed_valid (ps : Limits) (hf : Fixed x ps)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630) :
    Valid x (ps.map Prod.fst) (seed ps) ∧ Seen (ps.map Prod.fst) (used ps) := by
  induction ps with
  | nil => exact ⟨empty_valid _,by simp [Seen]⟩
  | cons pair ps ih =>
    obtain ⟨i,v⟩ := pair
    obtain ⟨hs,hv⟩ := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    have he : x i = v := hf _ (List.mem_cons_self ..)
    constructor
    · exact put_valid hs i v.toNat (by have := hl i; omega) (by have := hh i; omega)
    · intro k hk
      simp only [List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp [used]
      · simp [used,hv k hk]

def guided (b : Search.Box) (ps : Limits) (code : Nat) : Nat :=
  visit b 23 (seed ps) (used ps) code

theorem impossible {b : Search.Box} {ps : Limits} {code : Nat}
    (hx : Proper x) (hb : Search.Within x b)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630)
    (hf : Fixed x ps) (hc : guided b ps code = 1) : False := by
  obtain ⟨hs,hv⟩ := seed_valid ps hf hl hh
  exact visit_sound hx hb hl hh hs hv (fuel := 23) (g := code) (by
    change guided b ps code ≠ 0
    rw [hc]; decide)


/-- The two small domains of endpoint case 2. Either choice at index 11
eliminates the entire domain at index 18. -/
private def exBox (i : Idx) : Int × Int :=
  if i.val = 11 then (223,224) else if i.val = 18 then (405,406) else (0,630)

private def exEnds : Limits :=
  [(0,0),(1,1),(2,4),(3,12),(26,614),(27,623),(28,628),(29,630)]

example : guided exBox exEnds (11 + 32*(18 + 32*(18+32))) = 1 := by decide +kernel
example : guided exBox exEnds (11 + 32*(18+32)) = 0 := by decide +kernel
example : guided exBox exEnds (11 + 32*(11+32)) = 0 := by decide +kernel


set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A 94-instruction refutation for a 14-mark prefix in the hard box. -/
theorem hard94 {x : Idx → Int} (hx : Proper x) (hb : Search.Within x Hard.box)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630)
    (hf : Fixed x [(0,0),(1,1),(2,4),(3,10),(26,615),(27,623),(28,628),(29,630),
      (7,126),(22,491),(6,98),(23,515),(8,152),(21,469)]) : False :=
  impossible hx hb hl hh hf
    (code := 0x54929709c60b8c1705263149d269c15349e134c60b4297042e089a530a4d0a4c164ac271849498c6134c1718a2705c14944c9589ab146c289c1499)
    (by decide +kernel)


/-- Dropping the last fixed coordinate covers the full range for mark 21. -/
theorem hard778 {x : Idx → Int} (hx : Proper x) (hb : Search.Within x Hard.box)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630)
    (hf : Fixed x [(0, 0), (1, 1), (2, 4), (3, 10), (26, 615), (27, 623), (28, 628), (29, 630), (7, 126), (22, 491), (6, 98), (23, 515), (8, 152)]) : False :=
  impossible hx hb hl hh hf
    (code := 0x612532109c1a96b68d4b5306a6938a5b1625b0a52734be944d1346d12f4d1294d1f44be949aa699cd2f49149a528a4a88a4d2897d269a5134a4e697bb182e305c60a49d138c51382e298c1498c2705c1134c270aa2718294b8c6305c51534d318c1489c60a5c6305c1689262982969449714c156a4ad34c530525138c6149a60b45271852718294b82e274c60a4ca4b35152c6a8a97b938c16924ab0a9e0a4c2938c1653c2698297047b9497e0a9c296a49698c2d348a70552674c630aa2705c26982ce8a4d30a5270522a944a929a614a4ae4a4e289c15caa252ac1498a60a94d3184e14b5270572938c60b8c17182932a494b84e305c60b829318a4e934e0a9a4f09a6305a14b8217044d29852685260b256138c24a4c6309a60b8c51382e0a4a264ac4d58a36144e0a4ce30582938c16782bdc9a670a52f14c1738c60b9c530a7a9382e3184d305ce138494a9a17195a938c60ab560a5751544e689a2a78c616a9e0b34e305a6305c9318c17149a71895305c63145270554938c4954c530564cae4bd29728a9739cf715c54d3252e318c5149c1738c1729a4e94a27055512a9e1499a56a4d305c61325e14b5512b52d384e0b9c6305ce3054b92ac63182e3059e289c630b4ab0a4e0b951698c154a2b9ea2d3146bdae54e8929719a4949c6305c27182e495)
    (by decide +kernel)

end LeapsInBounds.Proofs.GolombThirty.Board
