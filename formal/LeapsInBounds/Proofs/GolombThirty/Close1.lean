module
public import LeapsInBounds.Proofs.GolombThirty.Bounds1
public section
namespace LeapsInBounds.Proofs.GolombThirty
set_option maxRecDepth 100000
theorem box1_impossible {x : Fin 30 → Int} (hx : Proper x)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10)
    (h26 : x 26 = 612) (h27 : x 27 = 623) (h28 : x 28 = 628) (h29 : x 29 = 630)
    : False := by
  have hf : Fixed x Box1.ends := by
    intro p hp
    simp only [Box1.ends, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h26
    · exact h27
    · exact h28
    · exact h29
  exact Box1.impossible hx hf hlo hhi
end LeapsInBounds.Proofs.GolombThirty
