module
public import LeapsInBounds.Proofs.GolombThirty.Bounds2
public import LeapsInBounds.Proofs.GolombThirty.SmallBoxes
public section
namespace LeapsInBounds.Proofs.GolombThirty
set_option maxRecDepth 100000
theorem box2_impossible {x : Fin 30 → Int} (hx : Proper x)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12)
    (h26 : x 26 = 614) (h27 : x 27 = 623) (h28 : x 28 = 628) (h29 : x 29 = 630)
    : False := by
  have hf : Fixed x Box2.ends := by
    intro p hp
    simp only [Box2.ends, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h26
    · exact h27
    · exact h28
    · exact h29
  apply no_box2 hx
  · intro i; unfold box2; split
    · have he : i = 11 := Fin.ext (by omega)
      subst i
      exact ⟨Box2.lo11 hx hf hlo hhi, Box2.hi11 hx hf hlo hhi⟩
    · have he : i = 18 := Fin.ext (by omega)
      subst i
      exact ⟨Box2.lo18 hx hf hlo hhi, Box2.hi18 hx hf hlo hhi⟩
    · exact ⟨hlo i,hhi i⟩
  · intro i v eq; unfold fixed2 at eq; split at eq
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
