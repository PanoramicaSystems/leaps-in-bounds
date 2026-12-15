module
public import LeapsInBounds.Proofs.GolombThirty.EndArithmetic
public import LeapsInBounds.Proofs.GolombThirty.EndEnumeration
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-!
# Possible ends at length 630

The unspent slack in Badaoui's weighted identity is only 2838. Its three
endpoint rows force the endpoint gaps to sum to 3 and tightly bound the
next two marks on either side. Enumerating these six offsets uses only
the twelve distinct differences within the two groups of four marks.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

private def localPairs : List (Fin 30 × Fin 30) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),
   (28,29),(27,29),(26,29),(27,28),(26,28),(26,27)]


theorem endpoint_shapes {x : Fin 30 → Int} (hx : Proper x) (hLen : x 29-x 0 ≤ 630) :
    x 29-x 0=630 ∧ offsets x ∈ endShapes := by
  have hB := bulk_bound hx
  have hS := six_bound hx
  have hE := eight_bound hx
  have hT := two_bound hx
  constructor
  · omega
  have inj : ∀ p ∈ localPairs, ∀ q ∈ localPairs,
      (x p.2 - x p.1).toNat = (x q.2 - x q.1).toNat → p = q := by
    have ordered : ∀ p ∈ localPairs, p.1 < p.2 := by decide
    intro p hp q hq h
    have h₁ := hx.mono (ordered p hp)
    have h₂ := hx.mono (ordered q hq)
    obtain ⟨ha,hb⟩ := hx.unique _ _ _ _ (ordered p hp) (ordered q hq) (by omega)
    exact Prod.ext ha hb
  have nod := List.Nodup.map_on inj (by decide : localPairs.Nodup)
  have h01 := hx.mono (by decide : (0 : Fin 30) < 1)
  have h12 := hx.mono (by decide : (1 : Fin 30) < 2)
  have h23 := hx.mono (by decide : (2 : Fin 30) < 3)
  have h26 := hx.mono (by decide : (26 : Fin 30) < 27)
  have h27 := hx.mono (by decide : (27 : Fin 30) < 28)
  have h28 := hx.mono (by decide : (28 : Fin 30) < 29)
  unfold offsets
  apply classify <;> try omega
  unfold localDists
  change [(x 1-x 0).toNat,(x 2-x 0).toNat,(x 3-x 0).toNat,
    (x 2-x 1).toNat,(x 3-x 1).toNat,(x 3-x 2).toNat,
    (x 29-x 28).toNat,(x 29-x 27).toNat,(x 29-x 26).toNat,
    (x 28-x 27).toNat,(x 28-x 26).toNat,(x 27-x 26).toNat].Nodup at nod
  have e0 : (x 2-x 0).toNat-(x 1-x 0).toNat = (x 2-x 1).toNat := by omega
  have e1 : (x 3-x 0).toNat-(x 1-x 0).toNat = (x 3-x 1).toNat := by omega
  have e2 : (x 3-x 0).toNat-(x 2-x 0).toNat = (x 3-x 2).toNat := by omega
  have e3 : (x 29-x 27).toNat-(x 29-x 28).toNat = (x 28-x 27).toNat := by omega
  have e4 : (x 29-x 26).toNat-(x 29-x 28).toNat = (x 28-x 26).toNat := by omega
  have e5 : (x 29-x 26).toNat-(x 29-x 27).toNat = (x 27-x 26).toNat := by omega
  rw [e0,e1,e2,e3,e4,e5]
  exact nod

end LeapsInBounds.Proofs.GolombThirty
