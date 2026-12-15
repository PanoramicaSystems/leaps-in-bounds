module

/-!
Convert an untrusted preorder search into small kernel reductions. A record
contains an index byte, an arity byte and that many little-endian UInt16
coordinates in descending order, followed by the children in the same order.
The output depends only on these integers. Each emitted join proves coverage
and each leaf proves exhaustion by kernel reduction.
-/
public meta section
namespace LeapsInBounds.Proofs.GolombThirty.EmitSearch

private inductive Piece where
  | leaf (size code : Nat)
  | branch (index : Nat) (kids : Array (Nat × Piece))

/-- Store the preorder instructions without their sentinel. As soon as a
subtree exceeds the leaf limit, keep its children as independent proofs. -/
private def parse (data : ByteArray) : Nat → Nat → Option (Nat × Piece)
  | 0, _ => none
  | depth+1, start => do
    guard (start + 2 ≤ data.size)
    let i := data[start]!.toNat
    let n := data[start+1]!.toNat
    let mut pos := start + 2 + 2*n
    guard (4 ≤ i && i ≤ 25 && n ≤ 31 && pos ≤ data.size)
    let mut kids := #[]
    let mut size := 1
    let mut code := i
    let mut prev := 631
    for j in [:n] do
      let k := start + 2 + 2*j
      let v := data[k]!.toNat + 256 * data[k+1]!.toNat
      guard (v < prev)
      prev := v
      let (stop, child) ← parse data depth pos
      pos := stop
      kids := kids.push (v,child)
      match child with
      | .leaf count bits =>
        if size + count ≤ 1500 then
          code := code ||| (bits <<< (5 * size))
        size := size + count
      | .branch .. => size := 1501
    if size ≤ 1500 then
      return (pos, .leaf size code)
    return (pos, .branch i kids.reverse)

/-- Emit postorder. Split.options enumerates values in ascending order. -/
private def emit : Nat → Piece → String → Array String → Option (String × Array String)
  | 0, _, _, _ => none
  | _+1, .leaf size code, _, decls =>
    let hex := String.ofList (Nat.toDigits 16 (code ||| (1 <<< (5 * size))))
    some ("FastBoard.leaf 0x" ++ hex ++ " (by decide +kernel)", decls)
  | depth+1, .branch i kids, ps, decls => do
    let mut out := decls
    let mut terms := ""
    let mut vals := #[]
    for (v, child) in kids do
      let (term, more) ← emit depth child s!"(({i},{v})::{ps})" out
      out := more
      terms := terms ++ "\n  · exact " ++ term
      vals := vals.push (toString v)
    let name := s!"branch{out.size}"
    let cases := String.intercalate " | " (List.replicate vals.size "rfl")
    let values := String.intercalate ", " vals.toList
    let cmd := s!"private theorem {name} : Split.Closed localBox {ps} := by\n" ++
      s!"  apply Split.join {i} (by decide +kernel) [{values}] (by decide +kernel)\n" ++
      "  intro v hv\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv\n" ++
      "  rcases hv with " ++ cases ++ terms
    return (name, out.push cmd)

/-- One command per entry for a namespace defining localBox and known.
Malformed records yield no declarations. -/
def source (data : ByteArray) : Array String := Id.run do
  let some (stop, root) := parse data 23 0 | return #[]
  if stop != data.size then return #[]
  let some (term, decls) := emit 23 root "known" #[] | return #[]
  return decls.push ("theorem closed : Split.Closed localBox known := " ++ term)

end LeapsInBounds.Proofs.GolombThirty.EmitSearch
