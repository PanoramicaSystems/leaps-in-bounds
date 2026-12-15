module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def clo8 : List (Nat × Nat) := [(27152318,m55),(27814570,m0),(21192053,m28),(17880795,m51),(5960265,m71),(14569536,m72),(662252,m73),(1324503,m74),(8609272,m75),(5960265,m76),(7947020,m77),(7284768,m78),(7284768,m79)]
theorem lo8 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 146 ≤ x 8 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 8 146 clo8 (by decide +kernel)
private def chi8 : List (Nat × Nat) := [(19162269,m13),(25065963,m0),(2836412,m38),(21108179,m11),(3957784,m20),(3133245,m21),(2506596,m66),(8575198,m39),(1253298,m80),(16820580,m81),(13588391,m47),(9828496,m82),(6266491,m83),(1253298,m84),(1253298,m85),(1253298,m86)]
theorem hi8 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 8 ≤ 167 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 8 167 chi8 (by decide +kernel)
private def clo9 : List (Nat × Nat) := [(30423280,m13),(19576720,m55),(28306878,m0),(7142857,m72),(10052910,m87),(1587302,m53),(7142857,m73),(10052910,m88),(10052910,m89),(4232804,m90),(7142857,m91),(7142857,m92),(7142857,m93)]
theorem lo9 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 167 ≤ x 9 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 9 167 clo9 (by decide +kernel)
private def chi9 : List (Nat × Nat) := [(21126761,m13),(9859155,m55),(20422535,m0),(17605634,m94),(13380282,m95),(21126761,m96),(1408451,m97)]
theorem hi9 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 9 ≤ 188 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 9 188 chi9 (by decide +kernel)
private def clo10 : List (Nat × Nat) := [(1838235,m13),(1102941,m0),(8088235,m9),(19485294,m50),(15073529,m98),(8088235,m99),(13235294,m54),(19485294,m100),(4044118,m101),(15073529,m102)]
theorem lo10 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 188 ≤ x 10 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 10 188 clo10 (by decide +kernel)
private def chi10 : List (Nat × Nat) := [(44318182,m13),(10227273,m55),(31818182,m0),(15340909,m37),(1136364,m22),(47727273,m47),(35795455,m61),(1136364,m103),(1136364,m104),(1136364,m105),(46590909,m106)]
theorem hi10 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 10 ≤ 209 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 10 209 chi10 (by decide +kernel)
private def clo11 : List (Nat × Nat) := [(6547619,m13),(41071429,m4),(13690476,m107),(5059524,m6),(41666667,m9),(12797619,m50),(6845238,m108),(595238,m87),(2083333,m109),(6845238,m110),(5059524,m111),(23511905,m112),(13988095,m113),(595238,m114),(4761905,m115),(2083333,m116)]
theorem lo11 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 211 ≤ x 11 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 11 211 clo11 (by decide +kernel)
private def chi11 : List (Nat × Nat) := [(65988372,m13),(69767442,m55),(52519380,m0),(43798450,m37),(4069767,m117),(5523256,m21),(25387597,m66),(11046512,m22),(40891473,m47),(4263566,m118),(4263566,m119),(2713178,m67),(4263566,m120),(4263566,m121),(4263566,m122),(5620155,m123)]
theorem hi11 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 11 ≤ 239 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 11 239 chi11 (by decide +kernel)
end LeapsInBounds.Proofs.GolombThirty.Box0
