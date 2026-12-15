module
public import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Possible ends at length 630

The unspent slack in Badaoui's weighted identity is only 2838. Its three
endpoint rows force the endpoint gaps to sum to 3 and tightly bound the
next two marks on either side. Enumerating these six offsets uses only
the twelve distinct differences within the two groups of four marks.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def offsets (x : Fin 30 → Int) : List Nat :=
  [(x 1-x 0).toNat, (x 2-x 0).toNat, (x 3-x 0).toNat,
   (x 29-x 28).toNat, (x 29-x 27).toNat, (x 29-x 26).toNat]

def endShapes : List (List Nat) :=
  [[1,4,10,2,7,15], [1,4,10,2,7,18], [1,4,12,2,7,16], [1,7,11,2,5,14],
   [2,7,15,1,4,10], [2,7,18,1,4,10], [2,7,16,1,4,12], [2,5,14,1,7,11]]

def localDists (x b c y d f : Nat) : List Nat :=
  [x,b,c,b-x,c-x,c-b, y,d,f,d-y,f-y,f-d]

private def endings : List (List Nat) := do
  let x ← [1,2]
  let y := 3-x
  let t ← [11,12]
  let b ← List.range (t+1)
  let d := t-b
  if ¬ (x < b ∧ y < d ∧ ([x,b,b-x,y,d,d-y] : List Nat).Nodup) then [] else do
   let c ← List.range (62-3*t)
   let f ← List.range (62-3*t-c)
   if b < c ∧ d < f ∧ (localDists x b c y d f).Nodup then
     pure [x,b,c,y,d,f]
   else []

private theorem enumeration : ∀ v ∈ endings, v ∈ endShapes := by decide

theorem classify {x b c y d f : Nat}
    (hx : 0 < x) (hy : 0 < y) (hxy : x+y = 3)
    (hlo : 11 ≤ b+d) (hhi : b+d ≤ 12) (ht : 3*(b+d)+c+f ≤ 61)
    (hxb : x<b) (hbc : b<c) (hyd : y<d) (hdf : d<f)
    (hn : (localDists x b c y d f).Nodup) :
    [x,b,c,y,d,f] ∈ endShapes := by
  apply enumeration
  have hy' : 3-x=y := by omega
  have hd' : b+d-b=d := by omega
  have hsub : ([x,b,b-x,y,d,d-y] : List Nat).Sublist (localDists x b c y d f) := by
    unfold localDists
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  have hp := hn.sublist hsub
  simp only [endings, List.bind_eq_flatMap, List.mem_flatMap]
  refine ⟨x, ?_, b+d, ?_, b, List.mem_range.mpr (by omega), ?_⟩
  · simp; omega
  · simp; omega
  · simp only [hy', hd', hxb, hyd, hp, and_self, not_true_eq_false, if_false, List.mem_flatMap]
    refine ⟨c,List.mem_range.mpr (by omega),f,List.mem_range.mpr (by omega),?_⟩
    simp [hbc,hdf,hn]


end LeapsInBounds.Proofs.GolombThirty
