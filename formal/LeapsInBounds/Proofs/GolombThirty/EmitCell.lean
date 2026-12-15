module
public meta import Lean.Elab.Command
public meta import LeapsInBounds.Proofs.GolombThirty.Plan
public meta import LeapsInBounds.Proofs.GolombThirty.EmitSearch

/-!
Generate ordinary proof declarations. All the inputs to the generator, its
search order and its output are untrusted. The only text passed to the parser
is built from fixed templates and natural numbers. Each inequality has a
separate kernel proof and the search theorem checks every live branch.

The input has two records per free coordinate, lower bound first. A record
starts with three base-64 digits, little endian, encoding value + 1024*count.
A zero count selects the original Hard.box bound. The next count triples
encode row + 512*weight. A weight of 511 indicates that the next three
digits hold the actual weight.
-/
public meta section
namespace LeapsInBounds.Proofs.GolombThirty.EmitCell
open Lean Elab Command

private def digit (c : Char) : Nat :=
  if c.isUpper then c.toNat - 'A'.toNat
  else if c.isLower then c.toNat - 'a'.toNat + 26
  else if c.isDigit then c.toNat - '0'.toNat + 52
  else if c == '+' then 62 else 63

private def unpack (s : String) : Array Nat := Id.run do
  let ds := s.toList.toArray.map digit
  let mut out := #[]
  for i in [:ds.size / 3] do
    out := out.push (ds[3*i]! + 64*ds[3*i+1]! + 4096*ds[3*i+2]!)
  return out

private def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error e => throwError "Cannot parse generated proof {e}\n{s}"
  | .ok stx => elabCommand stx

private def build (a b first : Nat) (data : String) : CommandElabM Unit := do
  emit (s!"def known : Limits := [(7,{a}),(22,{b})," ++
    "(0,0),(1,1),(2,4),(3,10),(26,615),(27,623),(28,628),(29,630)]")
  let words := unpack data
  let mut p := 0
  let mut box := Array.replicate 30 (0,0)
  let mut cases := "def localBox (i : Fin 30) : Int × Int :=\n  match i.val with\n"
  let mut narrow := "theorem narrow {x : Fin 30 → Int} (hx : Proper x) " ++
    "(hb : Search.Within x Hard.box) (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630) " ++
    "(hf : Fixed x known) : Search.Within x localBox := by\n" ++
    "  intro i\n  unfold localBox\n  split\n"
  for i in [4:26] do
    if i == 7 || i == 22 then continue
    let mut vs := #[]
    let mut terms := #[]
    for dir in [:2] do
      let recd := words[p]!
      p := p + 1
      let v := recd % 1024
      vs := vs.push v
      if recd / 1024 == 0 then
        terms := terms.push s!"(hb {i}).{dir+1}"
        continue
      let mut mix := #[]
      for _ in [:recd / 1024] do
        let t := words[p]!
        p := p + 1
        let mut w := t / 512
        if w == 511 then
          w := words[p]!
          p := p + 1
        mix := mix.push s!"({w},FastDual.Packed.r{t%512})"
      let tag := (if dir == 0 then "lo" else "hi") ++ toString i
      let goal := if dir == 0 then s!"{v} ≤ x {i}" else s!"x {i} ≤ {v}"
      let proj := if dir == 0 then "projectLow" else "projectHigh"
      emit (s!"private def {tag}Cuts : FastDual.Packed.Mix := [" ++
        String.intercalate "," mix.toList ++ "]")
      emit ("private theorem " ++ tag ++ " {x : Fin 30 → Int} (hx : Proper x) " ++
        "(hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630) (hf : Fixed x known) : " ++
        goal ++ " := by\n  obtain ⟨ll,uu⟩ := base_bounds x known hf hl hh\n" ++
        s!"  exact FastDual.Packed.{proj} hx ll uu {i} {v} {tag}Cuts (by decide +kernel)")
      terms := terms.push (tag ++ " hx hl hh hf")
    box := box.set! i (vs[0]!, vs[1]!)
    cases := cases ++ s!"  | {i} => ({vs[0]!},{vs[1]!})\n"
    narrow := narrow ++ s!"  · rename_i eq\n    have h : i = {i} := Fin.ext eq\n" ++
      s!"    subst i\n    exact ⟨{terms[0]!}, {terms[1]!}⟩\n"
  unless 3*p == data.length do throwError "Unused projection data"
  emit (cases ++ "  | _ => Hard.box i")
  emit (narrow ++ "  · exact hb i")
  let proofs := EmitSearch.source (Plan.generate a b first box)
  if proofs.isEmpty then throwError "Malformed search guide"
  for s in proofs do emit s
  emit ("theorem done : Split.Closed Hard.box known := by\n" ++
    "  intro x hx hb hl hh hf\n  exact closed hx (narrow hx hb hl hh hf) hl hh hf")

elab "golombCell " a:num b:num first:num data:str : command =>
  build a.getNat b.getNat first.getNat data.getString

end LeapsInBounds.Proofs.GolombThirty.EmitCell
