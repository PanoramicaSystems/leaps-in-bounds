module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def clo24 : List (Nat × Nat) := [(7078189,m0),(5761317,m37),(10329218,m38),(4156379,m139),(7325103,m151),(19135802,m8),(24650206,m9),(5514403,m310),(3168724,m311),(11028807,m35),(15390947,m239),(3168724,m312),(2345679,m313),(1810700,m314),(8065844,m315),(3168724,m316)]
theorem lo24 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 542 ≤ x 24 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 24 542 clo24 (by decide +kernel)
private def chi24 : List (Nat × Nat) := [(16471572,m13),(1421405,m0),(1923077,m21),(3762542,m39),(3846154,m41),(7525084,m44),(22909699,m45),(7525084,m46),(15384615,m97),(32441472,m286),(2341137,m270),(3762542,m317),(3762542,m318),(7525084,m319),(6772575,m320)]
theorem hi24 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 24 ≤ 566 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 24 566 chi24 (by decide +kernel)
private def clo25 : List (Nat × Nat) := [(3501094,m14),(3063457,m0),(16192560,m1),(21006565,m4),(23741794,m321),(7549234,m275),(5908096,m9),(21881838,m10),(875274,m322),(875274,m11),(6455142,m20),(765864,m323),(2954048,m324),(13676149,m325),(3501094,m326),(2735230,m327),(3501094,m328)]
theorem lo25 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 581 ≤ x 25 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 25 581 clo25 (by decide +kernel)
private def chi25 : List (Nat × Nat) := [(1,m15)]
theorem hi25 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 25 ≤ 604 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 25 604 chi25 (by decide +kernel)
end LeapsInBounds.Proofs.GolombThirty.Box0
