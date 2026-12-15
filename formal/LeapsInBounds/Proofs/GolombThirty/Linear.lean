module

public import LeapsInBounds.Proofs.GolombWindowFive
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.GolombThirty
open Finset LeapsInBounds.Proofs.GolombWindowFive

abbrev Row (n : Nat) := List (Fin n × Fin n)
def usable {n : Nat} (r : Row n) : Bool :=
  decide r.Nodup && r.all (fun p => decide (p.1 < p.2))
def rankLB (m : Nat) : Int := ((m * (m+1) / 2 : Nat) : Int)
private theorem rankLB_eq (m : Nat) : (∑ k ∈ Finset.range m, (1 + (k : ℤ))) = rankLB m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold rankLB
    have hh : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hh, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    push_cast
    ring

def score {n : Nat} (x : Fin n → Int) : Row n → Int
  | [] => 0
  | (i,j) :: r => (x j - x i) + score x r

structure Proper {n : Nat} (x : Fin n → Int) : Prop where
  mono : StrictMono x
  unique : ∀ i j k l : Fin n, i < j → k < l → x j - x i = x l - x k → i = k ∧ j = l

theorem score_lower {n : Nat} {x : Fin n → Int} (hx : Proper x)
    (r : Row n) (h : usable r = true) :
    rankLB r.length ≤ score x r := by
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  let d := fun p : Fin n × Fin n => x p.2 - x p.1
  have valid : ∀ p ∈ r.toFinset, p.1 < p.2 := fun p hp => h.2 p (List.mem_toFinset.mp hp)
  have inj : Set.InjOn d r.toFinset := by
    intro p hp q hq eq
    have he := hx.unique _ _ _ _ (valid p hp) (valid q hq) eq
    exact Prod.ext he.1 he.2
  have pos : ∀ z ∈ r.toFinset.image d, (1 : ℤ) ≤ z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hlt := hx.mono (valid p hp)
    dsimp [d]
    omega
  have H := Finset.sum_range_le_sum pos
  rw [Finset.card_image_of_injOn inj, Finset.sum_image inj, List.toFinset_card_of_nodup h.1,
    rankLB_eq, List.sum_toFinset _ h.1] at H
  refine H.trans_eq ?_
  clear H h pos inj valid
  induction r with
  | nil => rfl
  | cons a r ih => cases a; simp [score, d] at ih ⊢; exact ih

def indicator {n : Nat} (k i : Fin n) : Int := if k = i then 1 else 0
def column {n : Nat} : Row n → Fin n → Int
  | [], _ => 0
  | (i,j) :: r, k => indicator k j - indicator k i + column r k

def dot {n : Nat} (x c : Fin n → Int) : Int := ∑ k, c k * x k

private theorem dot_sum {n : Nat} (x a b : Fin n → Int) :
    dot x (fun i => a i + b i) = dot x a + dot x b := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_sub {n : Nat} (x a b : Fin n → Int) :
    dot x (fun i => a i - b i) = dot x a - dot x b := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_single {n : Nat} (x : Fin n → Int) (j : Fin n) :
    dot x (fun k => indicator k j) = x j := by
  unfold dot
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [indicator]
  · intro k _ h
    simp [indicator, h]

theorem score_eq_dot {n : Nat} (x : Fin n → Int) (r : Row n) :
    score x r = dot x (column r) := by
  induction r with
  | nil => simp [score, dot, column]
  | cons p r ih =>
    obtain ⟨i,j⟩ := p
    simp only [score, ih]
    change _ = dot x (fun k => (indicator k j - indicator k i) + column r k)
    rw [dot_sum, dot_sub, dot_single, dot_single]

private theorem mul_sum_int {α : Type*} (a : Int) (s : Finset α) (f : α → Int) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, mul_add]

abbrev Cuts (n : Nat) := List (Nat × Row n)
def rhs {n : Nat} : Cuts n → Int
  | [] => 0
  | (w,r) :: rs => (w : Int) * rankLB r.length + rhs rs
def lhs {n : Nat} : Cuts n → Fin n → Int
  | [], _ => 0
  | (w,r) :: rs, k => (w : Int) * column r k + lhs rs k

theorem cuts_sound {n : Nat} {x : Fin n → Int} (hx : Proper x)
    (c : Cuts n) (h : c.all (fun p => usable p.2) = true) :
    rhs c ≤ dot x (lhs c) := by
  induction c with
  | nil => simp [rhs, dot, lhs]
  | cons p rs ih =>
    obtain ⟨w,r⟩ := p
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hr := score_lower hx r h.1
    change rankLB r.length ≤ score x r at hr
    rw [score_eq_dot] at hr
    change (w : Int) * rankLB r.length + rhs rs ≤ dot x (fun k => (w : Int) * column r k + lhs rs k)
    rw [dot_sum]
    have he : dot x (fun k => (w : Int)* column r k) = (w : Int) * dot x (column r) := by
      simp [dot, mul_sum_int, mul_assoc]
    rw [he]
    exact add_le_add (Int.mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg _)) (ih h.2)

def boxMax {n : Nat} (lo hi c : Fin n → Int) : Int :=
  ∑ i, c i * (if 0 ≤ c i then hi i else lo i)

theorem box_sound {n : Nat} (x lo hi c : Fin n → Int)
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i) : dot x c ≤ boxMax lo hi c := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact Int.mul_le_mul_of_nonneg_left (hhi i) (by assumption)
  · exact Int.mul_le_mul_of_nonpos_left (by omega) (hlo i)


def submask {α : Type} : List α → Nat → List α
  | [], _ => []
  | p::r, m => if m%2 == 1 then p :: submask r (m/2) else submask r (m/2)

theorem submask_sublist {α : Type} (r : List α) (m : Nat) : (submask r m).Sublist r := by
  induction r generalizing m with
  | nil => exact .slnil
  | cons p r ih =>
    simp only [submask]
    split
    · exact .cons_cons p (ih _)
    · exact .cons p (ih _)

theorem usable_submask {n : Nat} (r : Row n) (hr : usable r = true) (m : Nat) :
    usable (submask r m) = true := by
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr ⊢
  have hs := submask_sublist r m
  exact ⟨hr.1.sublist hs, fun p hp => hr.2 p (hs.subset hp)⟩

def atI (v : List Int) (i : Fin 30) := v[i.val]?.getD 0

theorem excludes {x : Fin 30 → Int} (hx : Proper x)
    (lo hi : Fin 30 → Int) (c : Cuts 30)
    (hc : c.all (fun p => usable p.2) = true)
    (hcut : boxMax lo hi (lhs c) < rhs c)
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i) : False :=
    (not_lt_of_ge ((cuts_sound hx c hc).trans (box_sound x lo hi _ hlo hhi))) hcut


def combinations30 : Row 30 :=
  ((List.finRange 30).product (List.finRange 30)).filter (fun p => decide (p.1 < p.2))
theorem combinations30_ok : usable combinations30 = true := by
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · exact ((List.nodup_finRange 30).product (List.nodup_finRange 30)).filter _
  · intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2

abbrev Limits := List (Fin 30 × Int)
def base (l : Limits) (v : Int) (i : Fin 30) : Int :=
  match l with
  | [] => v
  | (j,z) :: l => if i = j then z else base l v i

def Fixed (x : Fin 30 → Int) (l : Limits) : Prop :=
  ∀ p ∈ l, x p.1 = p.2

theorem base_bounds (x : Fin 30 → Int) (l : Limits) (H : Fixed x l)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 630) :
    (∀ i, base l 0 i ≤ x i) ∧ (∀ i, x i ≤ base l 630 i) := by
  induction l with
  | nil => exact ⟨h0,h1⟩
  | cons p l ih =>
    obtain ⟨j,z⟩ := p
    have H' : Fixed x l := fun p hp => H p (List.mem_cons_of_mem _ hp)
    have he : x j = z := H _ (List.mem_cons_self ..)
    obtain ⟨ha,hb⟩ := ih H'
    constructor <;> intro i <;> by_cases eq : i = j
    · subst i; simp [base,he]
    · simpa [base,eq] using ha i
    · subst i; simp [base,he]
    · simpa [base,eq] using hb i

def override (base : Fin 30 → Int) (i : Fin 30) (v : Int) (k : Fin 30) : Int :=
  if k = i then v else base k

def unpack (terms : List (Nat × Nat)) : Cuts 30 :=
  terms.map (fun p => (p.1, submask combinations30 p.2))

theorem packed_sound {x : Fin 30 → Int} (hx : Proper x)
    (l h : Fin 30 → Int) (c : List (Nat × Nat))
    (hn : boxMax l h (lhs (unpack c)) < rhs (unpack c)) :
    (∀ i, l i ≤ x i) → (∀ i, x i ≤ h i) → False := by
  apply excludes hx l h (unpack c) _ hn
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  exact usable_submask _ combinations30_ok _

theorem projectLow {x l h : Fin 30 → Int} (hx : Proper x)
    (hl : ∀ i, l i ≤ x i) (hh : ∀ i, x i ≤ h i)
    (i : Fin 30) (v : Int) (c : List (Nat × Nat))
    (hc : boxMax l (override h i (v-1)) (lhs (unpack c)) < rhs (unpack c)) : v ≤ x i := by
  by_contra H
  apply packed_sound hx l (override h i (v-1)) c hc hl
  intro k
  by_cases eq : k = i
  · subst k; simp [override]; omega
  · simpa [override,eq] using hh k

theorem projectHigh {x l h : Fin 30 → Int} (hx : Proper x)
    (hl : ∀ i, l i ≤ x i) (hh : ∀ i, x i ≤ h i)
    (i : Fin 30) (v : Int) (c : List (Nat × Nat))
    (hc : boxMax (override l i (v+1)) h (lhs (unpack c)) < rhs (unpack c)) : x i ≤ v := by
  by_contra H
  apply packed_sound hx (override l i (v+1)) h c hc _ hh
  intro k
  by_cases eq : k = i
  · subst k; simp [override]; omega
  · simpa [override,eq] using hl k

end LeapsInBounds.Proofs.GolombThirty
