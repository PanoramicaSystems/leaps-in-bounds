module
public import LeapsInBounds.Proofs.GolombThirty.FastDual
import Mathlib.Tactic.Ring

/-!
Mixed-radix implementation of nonnegative combinations of small coefficients.
Each radix digit is shifted by 32 per unit of total weight. The proof checks
the digit limits on the input rows and an overall weight bound before using
the multiplication and addition of whole words to combine the inequalities.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.FastDual.Packed

def radix : Nat := 16777216
def digit (u i : Nat) : Nat := u / radix^i % radix

theorem split (w u v : Nat) :
    w*u+v = (w*(u%radix)+v%radix)+radix*(w*(u/radix)+v/radix) := by
  calc
    _ = w * (u%radix + radix*(u/radix)) + (v%radix + radix*(v/radix)) := by
      rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by ring

theorem noCarry (w u v : Nat)
    (hc : ∀ j : Fin 30, w*digit u j.val + digit v j.val < radix)
    (j : Fin 30) : digit (w*u+v) j.val = w*digit u j.val + digit v j.val := by
  have step : ∀ i : Nat, i < 30 →
      (w*u+v) / radix^i = w*(u/radix^i)+v/radix^i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hc ⟨i, by omega⟩
      change w * (u / radix^i % radix) + v / radix^i % radix < radix at h
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega),
        split w (u/radix^i) (v/radix^i), Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt h, Nat.zero_add, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold digit
  rw [step j.val j.isLt, split w (u/radix^j.val) (v/radix^j.val),
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (hc j)

structure Piece where
  word : Nat
  rhs : Int
  small : ∀ j : Fin 30, digit word j.val ≤ 64
  sound : ∀ {x : Vec}, Proper x → rhs ≤ dot x (fun j => (digit word j.val : Int) - 32)

def pack (r : Cut) (u : Nat)
    (h : ∀ j : Fin 30, digit u j.val ≤ 64 ∧ (digit u j.val : Int)-32 = r.coeff j) :
    Piece where
  word := u
  rhs := r.bound
  small := fun j => (h j).1
  sound := by
    intro x hx
    have e : (fun j : Fin 30 => (digit u j.val : Int)-32) = r.coeff :=
      funext fun j => (h j).2
    rw [e]
    exact r.sound hx

abbrev Mix := List (Nat × Piece)
def mass : Mix → Nat
  | [] => 0
  | (w,_) :: rs => w + mass rs

def word : Mix → Nat
  | [] => 0
  | (w,r) :: rs => w * r.word + word rs

def rhs : Mix → Int
  | [] => 0
  | (w,r) :: rs => (w : Int) * r.rhs + rhs rs

def coeff (s : Mix) (j : Fin 30) : Int :=
  (digit (word s) j.val : Int) - 32 * (mass s : Int)

def unpack : Mix → FastDual.Mix
  | [] => []
  | (w,r) :: rs => (w, ⟨fun j => (digit r.word j.val : Int)-32, r.rhs, r.sound⟩) :: unpack rs

theorem rhs_eq (s : Mix) : rhs s = bound (unpack s) := by
  induction s with
  | nil => rfl
  | cons p rs ih => obtain ⟨w,r⟩ := p; simp [rhs, ih, bound, unpack]

theorem read (s : Mix) (h : 64*mass s < radix) :
    (∀ j : Fin 30, digit (word s) j.val ≤ 64*mass s) ∧ coeff s = FastDual.coeff (unpack s) := by
  induction s with
  | nil => simp [digit, word, mass, coeff, unpack, FastDual.coeff, funext_iff]
  | cons p rs ih =>
    obtain ⟨w,r⟩ := p
    change 64*(w+mass rs) < radix at h
    obtain ⟨small, eq⟩ := ih (by omega)
    have hh (j : Fin 30) : w*digit r.word j.val + digit (word rs) j.val ≤ 64*(w+mass rs) := by
      have h1 := Nat.mul_le_mul_left w (r.small j)
      have h2 := small j
      omega
    have hw := noCarry w r.word (word rs) (fun j => lt_of_le_of_lt (hh j) h)
    constructor
    · intro j
      rw [word, hw]
      exact hh j
    · funext j
      have he := congrFun eq j
      simp only [unpack, FastDual.coeff, ← he]
      unfold coeff
      rw [word, hw, mass]
      push_cast
      ring

theorem projectLow {x l h : Vec} (hx : Proper x)
    (hl : ∀ i, l i ≤ x i) (hh : ∀ i, x i ≤ h i)
    (i : Fin 30) (v : Int) (c : Mix)
    (hc : 64*mass c < radix ∧ boxMax l (override h i (v-1)) (coeff c) < rhs c) : v ≤ x i := by
  have hn := hc.2
  rw [(read c hc.1).2, rhs_eq] at hn
  exact FastDual.projectLow hx hl hh i v (unpack c) hn

theorem projectHigh {x l h : Vec} (hx : Proper x)
    (hl : ∀ i, l i ≤ x i) (hh : ∀ i, x i ≤ h i)
    (i : Fin 30) (v : Int) (c : Mix)
    (hc : 64*mass c < radix ∧ boxMax (override l i (v+1)) h (coeff c) < rhs c) : x i ≤ v := by
  have hn := hc.2
  rw [(read c hc.1).2, rhs_eq] at hn
  exact FastDual.projectHigh hx hl hh i v (unpack c) hn

end LeapsInBounds.Proofs.GolombThirty.FastDual.Packed
