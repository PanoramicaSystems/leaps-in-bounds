module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def clo4 : List (Nat × Nat) := [(8401639,m0),(2663934,m1),(1844262,m2),(3483607,m3),(7786885,m4),(19057377,m5),(2663934,m6),(9836066,m7),(5942623,m8),(10860656,m9),(7172131,m10),(3688525,m11),(1434426,m12)]
theorem lo4 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 22 ≤ x 4 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 4 22 clo4 (by decide +kernel)
private def chi4 : List (Nat × Nat) := [(27409639,m13),(5542169,m14),(24457831,m0),(13253012,m15),(5542169,m16),(4939759,m17),(4277108,m18),(3012048,m19),(16265060,m20),(15120482,m21),(22168675,m22),(28975904,m23),(33855422,m24),(5542169,m25),(602410,m26)]
theorem hi4 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 4 ≤ 47 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 4 47 chi4 (by decide +kernel)
private def clo5 : List (Nat × Nat) := [(16071429,m13),(9642857,m0),(7500000,m27),(7500000,m28),(9285714,m29),(7500000,m9),(28214286,m11),(1428571,m30),(7500000,m31),(8571429,m32),(8928571,m33),(7500000,m34),(14285714,m35),(14285714,m36)]
theorem lo5 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 62 ≤ x 5 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 5 62 clo5 (by decide +kernel)
private def chi5 : List (Nat × Nat) := [(9802632,m13),(9144737,m0),(9539474,m37),(1184211,m38),(13750000,m21),(4144737,m23),(8289474,m39),(16644737,m40),(10855263,m41),(4144737,m42),(5855263,m43),(4144737,m44),(11710526,m45),(10000000,m46),(4144737,m47),(4144737,m48)]
theorem hi5 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 5 ≤ 85 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 5 85 chi5 (by decide +kernel)
private def clo6 : List (Nat × Nat) := [(12068966,m13),(48275862,m49),(3448276,m50),(22413793,m51),(6896552,m52),(8620690,m53),(5172414,m54)]
theorem lo6 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 98 ≤ x 6 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 6 98 clo6 (by decide +kernel)
private def chi6 : List (Nat × Nat) := [(25925926,m13),(14814815,m55),(10905350,m37),(4526749,m56),(24279835,m47),(9053498,m57),(19753086,m58),(9053498,m59),(4526749,m60),(2674897,m61),(9053498,m62),(11111111,m63)]
theorem hi6 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 6 ≤ 116 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 6 116 chi6 (by decide +kernel)
private def clo7 : List (Nat × Nat) := [(40776699,m55),(6796117,m0),(35922330,m2),(28155340,m9),(19417476,m51),(4854369,m52),(32038835,m53)]
theorem lo7 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 126 ≤ x 7 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 7 126 clo7 (by decide +kernel)
private def chi7 : List (Nat × Nat) := [(7,m55),(21,m0),(35,m37),(40,m4),(9,m64),(67,m65),(18,m66),(31,m47),(9,m67),(13,m68),(22,m69),(4,m70)]
theorem hi7 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 7 ≤ 141 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 7 141 chi7 (by decide +kernel)
end LeapsInBounds.Proofs.GolombThirty.Box0
