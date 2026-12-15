module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data

/-!
A cut stores its thirty coefficients and triangular lower bound. The proof
that the coefficients come from a subset of pair distances is checked once.
The kernel can then combine the small, shared coefficient tables directly.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.GolombThirty.FastDual

open Finset
abbrev Vec := Fin 30 → Int

structure Cut where
  coeff : Vec
  bound : Int
  sound : ∀ {x : Vec}, Proper x → bound ≤ dot x coeff

def fromMask (m : Nat) (c : List Int) (b : Int)
    (hc : ∀ i : Fin 30, column (submask combinations30 m) i = atI c i)
    (hb : rankLB (submask combinations30 m).length = b) : Cut where
  coeff := atI c
  bound := b
  sound := by
    intro x hx
    have h := score_lower hx _ (usable_submask _ combinations30_ok m)
    rw [score_eq_dot, funext hc, hb] at h
    exact h

abbrev Mix := List (Nat × Cut)

def bound : Mix → Int
  | [] => 0
  | (w,r) :: rs => (w : Int) * r.bound + bound rs

def coeff : Mix → Vec
  | [] => fun _ => 0
  | (w,r) :: rs => fun k => (w : Int) * r.coeff k + coeff rs k

private theorem mul_sum_int {α : Type*} (a : Int) (s : Finset α) (f : α → Int) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, mul_add]

theorem sound {x : Vec} (hx : Proper x) (c : Mix) : bound c ≤ dot x (coeff c) := by
  induction c with
  | nil => simp [dot, bound, coeff]
  | cons p rs ih =>
    obtain ⟨w,r⟩ := p
    have hr := r.sound hx
    change (w : Int) * r.bound + bound rs ≤
      dot x (fun k => (w : Int) * r.coeff k + coeff rs k)
    have he : dot x (fun k => (w : Int) * r.coeff k + coeff rs k) =
        (w : Int) * dot x r.coeff + dot x (coeff rs) := by
      simp [dot, add_mul, Finset.sum_add_distrib, mul_sum_int, mul_assoc]
    rw [he]
    exact add_le_add (Int.mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg _)) ih

theorem projectLow {x l h : Vec} (hx : Proper x)
    (hl : ∀ i, l i ≤ x i) (hh : ∀ i, x i ≤ h i)
    (i : Fin 30) (v : Int) (c : Mix)
    (hc : boxMax l (override h i (v-1)) (coeff c) < bound c) : v ≤ x i := by
  by_contra H
  apply (not_lt_of_ge ((sound hx c).trans (box_sound _ l (override h i (v-1)) _ hl _))) hc
  intro k
  by_cases eq : k = i
  · subst k; simp [override]; omega
  · simpa [override,eq] using hh k

theorem projectHigh {x l h : Vec} (hx : Proper x)
    (hl : ∀ i, l i ≤ x i) (hh : ∀ i, x i ≤ h i)
    (i : Fin 30) (v : Int) (c : Mix)
    (hc : boxMax (override l i (v+1)) h (coeff c) < bound c) : x i ≤ v := by
  by_contra H
  apply (not_lt_of_ge ((sound hx c).trans (box_sound _ (override l i (v+1)) h _ _ hh))) hc
  intro k
  by_cases eq : k = i
  · subst k; simp [override]; omega
  · simpa [override,eq] using hl k

end LeapsInBounds.Proofs.GolombThirty.FastDual
