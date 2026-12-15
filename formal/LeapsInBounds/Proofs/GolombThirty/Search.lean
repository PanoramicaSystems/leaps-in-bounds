module
public import LeapsInBounds.Proofs.GolombThirty.Linear

@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty
namespace Search

abbrev Assignment := Fin 30 → Option Int
abbrev Box := Fin 30 → Int × Int

/-- Every specified entry of an assignment is an actual mark position. -/
def Agrees (x : Fin 30 → Int) (a : Assignment) : Prop :=
  ∀ i v, a i = some v → x i = v

def Within (x : Fin 30 → Int) (b : Box) : Prop :=
  ∀ i, (b i).1 ≤ x i ∧ x i ≤ (b i).2

def place (a : Assignment) (i : Fin 30) (v : Int) : Assignment :=
  fun k => if k = i then some v else a k

private theorem agrees_place {x : Fin 30 → Int} {a : Assignment} (ha : Agrees x a)
    (i : Fin 30) : Agrees x (place a i (x i)) := by
  intro k v h
  by_cases hk : k = i
  · subst k; simpa [place] using h
  · exact ha _ _ (by simpa [place, hk] using h)

def values (lo hi : Int) : List Int :=
  (List.range (hi-lo+1).toNat).map (fun (k : Nat) => lo + (k : Int))

private theorem mem_values {lo v hi : Int} (hlo : lo ≤ v) (hhi : v ≤ hi) :
    v ∈ values lo hi := by
  refine List.mem_map.mpr ⟨(v-lo).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

/-- Check a named collision between two distinct ordered pairs of marks. -/
def clash (a : Assignment) (i j k l : Fin 30) : Bool :=
  match a i, a j, a k, a l with
  | some u, some v, some s, some t =>
    decide (i < j ∧ k < l ∧ (i ≠ k ∨ j ≠ l) ∧ v-u=t-s)
  | _, _, _, _ => false

private theorem clash_impossible {x : Fin 30 → Int} (hx : Proper x)
    {a : Assignment} (ha : Agrees x a) {i j k l : Fin 30} (h : clash a i j k l = true) :
    False := by
  unfold clash at h
  cases hi : a i with
  | none => simp [hi] at h
  | some u =>
    cases hj : a j with
    | none => simp [hi,hj] at h
    | some v =>
      cases hk : a k with
      | none => simp [hi,hj,hk] at h
      | some s =>
        cases hl : a l with
        | none => simp [hi,hj,hk,hl] at h
        | some t =>
          simp only [hi,hj,hk,hl,decide_eq_true_eq] at h
          obtain ⟨hij,hkl,hne,heq⟩ := h
          have hh := hx.unique i j k l hij hkl (by
            rw [ha _ _ hj, ha _ _ hi, ha _ _ hl, ha _ _ hk]; exact heq)
          rcases hne with hn | hn
          · exact hn hh.1
          · exact hn hh.2

/-- Leaves name the two colliding mark pairs. A split supplies a checked
subtree for every value in the projected integer interval for its index. -/
inductive Tree where
  | collision (i j k l : Fin 30)
  | split (i : Fin 30) (children : List (Int × Tree))

def check : Nat → Box → Assignment → Tree → Bool
  | 0, _, _, _ => false
  | _+1, _, a, .collision i j k l => clash a i j k l
  | fuel+1, b, a, .split i children =>
    (values (b i).1 (b i).2).all fun v =>
      children.any fun p => p.1 == v && check fuel b (place a i v) p.2

/-- Kernel soundness of finite, certificate-guided collision search. -/
theorem impossible {x : Fin 30 → Int} (hx : Proper x) {b : Box}
    (hb : Within x b) {a : Assignment} (ha : Agrees x a) {t : Tree} {fuel : Nat}
    (h : check fuel b a t = true) : False := by
  induction fuel generalizing a t with
  | zero => simp [check] at h
  | succ fuel ih =>
    cases t with
    | collision i j k l => exact clash_impossible hx ha h
    | split i children =>
      simp only [check, List.all_eq_true] at h
      have hs := h (x i) (mem_values (hb i).1 (hb i).2)
      obtain ⟨p, _, hp⟩ := List.any_eq_true.mp hs
      simp only [Bool.and_eq_true] at hp
      exact ih (agrees_place ha i) hp.2

end Search
end LeapsInBounds.Proofs.GolombThirty
