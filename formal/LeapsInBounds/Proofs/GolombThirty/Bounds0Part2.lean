module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def clo12 : List (Nat × Nat) := [(13157895,m55),(6578947,m2),(25000000,m64),(32894737,m9),(1315789,m52),(11842105,m108),(5263158,m54),(21052632,m124),(21052632,m125),(21052632,m126)]
theorem lo12 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 239 ≤ x 12 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 12 239 clo12 (by decide +kernel)
private def chi12 : List (Nat × Nat) := [(29968454,m13),(1261830,m14),(5362776,m55),(25118297,m0),(3154574,m21),(8359621,m97),(9305994,m127),(13958991,m128),(6309148,m129),(1261830,m130),(8832808,m131),(11435331,m132),(1261830,m133),(1261830,m134),(2523659,m135),(10173502,m136),(8635647,m137),(512618,m138)]
theorem hi12 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 12 ≤ 268 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 12 268 chi12 (by decide +kernel)
private def clo13 : List (Nat × Nat) := [(29261954,m55),(2546778,m4),(2546778,m139),(2390852,m98),(19672557,m140),(1039501,m141),(103950,m101),(16060291,m142),(3612266,m143),(2390852,m144),(155925,m145),(10680873,m146),(6003119,m147),(33160083,m148),(4677755,m149),(2390852,m150)]
theorem lo13 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 264 ≤ x 13 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 13 264 clo13 (by decide +kernel)
private def chi13 : List (Nat × Nat) := [(24911771,m13),(25679884,m0),(2864854,m151),(7141374,m21),(12435126,m152),(13826033,m153),(1432427,m154),(9985468,m155),(1432427,m156),(13493876,m157),(1432427,m158),(1432427,m159),(24330496,m160),(12850322,m161),(11417895,m162),(1432427,m163),(5231472,m164),(1660785,m165)]
theorem hi13 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 13 ≤ 291 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 13 291 chi13 (by decide +kernel)
private def clo14 : List (Nat × Nat) := [(4395604,m55),(19780220,m4),(3296703,m139),(5494505,m166),(24175824,m167),(1098901,m168),(9890110,m169),(2197802,m170),(19780220,m171),(4395604,m172),(16483516,m173),(2197802,m174),(3296703,m175),(6593407,m176)]
theorem lo14 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 289 ≤ x 14 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 14 289 clo14 (by decide +kernel)
private def chi14 : List (Nat × Nat) := [(3658537,m13),(20731707,m21),(4878049,m177),(7317073,m22),(2439024,m134),(21951220,m178),(14634146,m179),(17073171,m180),(7317073,m181),(2439024,m182),(7317073,m183),(4878049,m184),(2439024,m185),(2439024,m186),(9756098,m187),(7317073,m188)]
theorem hi14 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 14 ≤ 315 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 14 315 chi14 (by decide +kernel)
private def clo15 : List (Nat × Nat) := [(1043841,m28),(5427975,m2),(6054280,m4),(32359081,m9),(2713987,m98),(14196242,m189),(7098121,m190),(7098121,m191),(15657620,m192),(20250522,m193),(5636743,m194),(12108559,m195),(13152401,m196),(2087683,m197)]
theorem lo15 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 313 ≤ x 15 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 15 313 clo15 (by decide +kernel)
private def chi15 : List (Nat × Nat) := [(11365180,m55),(19085352,m22),(3260131,m198),(21485171,m47),(11206701,m199),(13606520,m200),(20058863,m201),(1199909,m202),(2954494,m203),(1199909,m204),(713154,m205),(1199909,m206),(9938873,m207),(4912837,m208),(6225945,m209),(4211003,m210),(1426307,m211)]
theorem hi15 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 15 ≤ 339 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 15 339 chi15 (by decide +kernel)
end LeapsInBounds.Proofs.GolombThirty.Box0
