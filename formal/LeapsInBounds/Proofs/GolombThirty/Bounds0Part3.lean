module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def clo16 : List (Nat × Nat) := [(17910448,m13),(25373134,m0),(14925373,m28),(13432836,m9),(4477612,m50),(4477612,m212),(31343284,m88),(2985075,m213),(1492537,m214),(11940299,m215),(7462687,m216),(4477612,m217),(8955224,m218),(4477612,m219),(13432836,m220),(1492537,m221),(7462687,m222)]
theorem lo16 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 337 ≤ x 16 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 16 337 clo16 (by decide +kernel)
private def chi16 : List (Nat × Nat) := [(12643678,m55),(212857,m44),(4001703,m198),(21839080,m47),(3150277,m223),(11409110,m224),(6683695,m225),(10685398,m226),(723712,m227),(1106854,m228),(12005109,m229),(14687101,m230),(10046828,m231),(20817369,m232),(212857,m233),(3873989,m234)]
theorem hi16 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 16 ≤ 364 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 16 364 chi16 (by decide +kernel)
private def clo17 : List (Nat × Nat) := [(29636711,m13),(39196941,m0),(13193117,m37),(573614,m235),(18164436,m236),(7074570,m9),(573614,m237),(7074570,m238),(21223709,m239),(3059273,m240),(22179732,m241),(20650096,m242),(2868069,m243),(18164436,m244),(3632887,m245)]
theorem lo17 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 360 ≤ x 17 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 17 360 clo17 (by decide +kernel)
private def chi17 : List (Nat × Nat) := [(2,m55),(10,m37),(9,m21),(14,m154),(18,m123),(10,m246),(1,m247),(4,m248),(7,m249),(14,m250),(3,m251),(2,m252)]
theorem hi17 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 17 ≤ 388 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 17 388 chi17 (by decide +kernel)
private def clo18 : List (Nat × Nat) := [(24528302,m13),(21698113,m55),(50943396,m0),(42452830,m37),(81132075,m4),(9433962,m139),(4716981,m64),(85849057,m9),(18867925,m56),(52830189,m72),(14150943,m253),(4716981,m254)]
theorem lo18 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 390 ≤ x 18 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 18 390 clo18 (by decide +kernel)
private def chi18 : List (Nat × Nat) := [(21120690,m13),(18596059,m21),(19519704,m22),(11514778,m23),(2586207,m255),(21366995,m80),(1108374,m198),(2401478,m223),(6403941,m134),(6403941,m252),(19950739,m256),(3694581,m257),(1847291,m258),(2401478,m259),(16564039,m260),(1293103,m261),(4556650,m262)]
theorem hi18 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 18 ≤ 416 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 18 416 chi18 (by decide +kernel)
private def clo19 : List (Nat × Nat) := [(2,m13),(1,m37),(2,m139),(2,m50),(2,m263),(1,m61)]
theorem lo19 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 418 ≤ x 19 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 19 418 clo19 (by decide +kernel)
private def chi19 : List (Nat × Nat) := [(28056112,m13),(6062124,m14),(17785571,m0),(16032064,m264),(2505010,m21),(4158317,m78),(16032064,m97),(18186373,m106),(3106212,m265),(4158317,m250),(6062124,m266),(1202405,m267),(16282565,m268),(4659319,m269),(4158317,m270),(1903808,m271)]
theorem hi19 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 19 ≤ 440 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 19 440 chi19 (by decide +kernel)
end LeapsInBounds.Proofs.GolombThirty.Box0
