module
public import LeapsInBounds.Proofs.GolombThirty.Bounds3
public import LeapsInBounds.Proofs.GolombThirty.SmallBoxes
public section
namespace LeapsInBounds.Proofs.GolombThirty
set_option maxRecDepth 100000
theorem box3_impossible {x : Fin 30 → Int} (hx : Proper x)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11)
    (h26 : x 26 = 616) (h27 : x 27 = 625) (h28 : x 28 = 628) (h29 : x 29 = 630)
    : False := by
  have hf : Fixed x Box3.ends := by
    intro p hp
    simp only [Box3.ends, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h26
    · exact h27
    · exact h28
    · exact h29
  apply no_box3 hx
  · intro i; unfold box3; split
    · have he : i = 9 := Fin.ext (by omega)
      subst i
      exact ⟨Box3.lo9 hx hf hlo hhi, Box3.hi9 hx hf hlo hhi⟩
    · have he : i = 10 := Fin.ext (by omega)
      subst i
      exact ⟨Box3.lo10 hx hf hlo hhi, Box3.hi10 hx hf hlo hhi⟩
    · have he : i = 12 := Fin.ext (by omega)
      subst i
      exact ⟨Box3.lo12 hx hf hlo hhi, Box3.hi12 hx hf hlo hhi⟩
    · have he : i = 17 := Fin.ext (by omega)
      subst i
      exact ⟨Box3.lo17 hx hf hlo hhi, Box3.hi17 hx hf hlo hhi⟩
    · have he : i = 19 := Fin.ext (by omega)
      subst i
      exact ⟨Box3.lo19 hx hf hlo hhi, Box3.hi19 hx hf hlo hhi⟩
    · have he : i = 20 := Fin.ext (by omega)
      subst i
      exact ⟨Box3.lo20 hx hf hlo hhi, Box3.hi20 hx hf hlo hhi⟩
    · exact ⟨hlo i,hhi i⟩
  · intro i v eq; unfold fixed3 at eq; split at eq
    · have he : i = 0 := Fin.ext (by omega)
      subst i; cases eq; exact h0
    · have he : i = 1 := Fin.ext (by omega)
      subst i; cases eq; exact h1
    · have he : i = 2 := Fin.ext (by omega)
      subst i; cases eq; exact h2
    · have he : i = 3 := Fin.ext (by omega)
      subst i; cases eq; exact h3
    · have he : i = 26 := Fin.ext (by omega)
      subst i; cases eq; exact h26
    · have he : i = 27 := Fin.ext (by omega)
      subst i; cases eq; exact h27
    · have he : i = 28 := Fin.ext (by omega)
      subst i; cases eq; exact h28
    · have he : i = 29 := Fin.ext (by omega)
      subst i; cases eq; exact h29
    · contradiction
end LeapsInBounds.Proofs.GolombThirty
