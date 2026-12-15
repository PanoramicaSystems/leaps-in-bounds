module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Partition
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def coeff : Limits → Fin 30 → Int
  | [], _ => 0
  | (i,a)::r, k => (if k=i then a else 0) + coeff r k

def expression (x : Fin 30 → Int) : Limits → Int
  | [] => 0
  | (i,a)::r => a*x i + expression x r

theorem eval_coeff (x : Fin 30 → Int) (s : Limits) :
    dot x (coeff s) = expression x s := by
  induction s with
  | nil => simp [dot, coeff, expression]
  | cons p s ih =>
    obtain ⟨i,a⟩ := p
    unfold dot at *
    simp only [coeff, add_mul, Finset.sum_add_distrib, ih, expression]
    congr 1
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro k _ h
      simp [h]

theorem sparse_rank {x : Fin 30 → Int} (hx : Proper x)
    (r : List (Nat × Nat)) (c : Limits) (v : Int)
    (h₁ : rhs (unpack r) = v)
    (h₂ : ∀ i, lhs (unpack r) i = coeff c i) : v ≤ expression x c := by
  have h := cuts_sound hx (unpack r) (by
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact usable_submask _ combinations30_ok _)
  rw [h₁, funext h₂, eval_coeff] at h
  exact h


end LeapsInBounds.Proofs.GolombThirty.Partition
