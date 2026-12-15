module
public import LeapsInBounds.Proofs.GolombThirty.Bounds0Data
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def clo20 : List (Nat × Nat) := [(16554054,m13),(29729730,m55),(12162162,m0),(20270270,m37),(22972973,m264),(11486486,m4),(11486486,m64),(22972973,m9),(11486486,m272),(11486486,m70),(3040541,m273),(14189189,m274)]
theorem lo20 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 439 ≤ x 20 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 20 439 clo20 (by decide +kernel)
private def chi20 : List (Nat × Nat) := [(20212766,m13),(35106383,m55),(34042553,m0),(1595745,m38),(12765957,m275),(7446809,m276),(22340426,m198),(2127660,m160),(7446809,m277),(7446809,m278),(9574468,m279),(12765957,m280),(531915,m281)]
theorem hi20 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 20 ≤ 460 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 20 460 chi20 (by decide +kernel)
private def clo21 : List (Nat × Nat) := [(14817416,m13),(10650749,m14),(23572097,m0),(8988764,m282),(3113296,m38),(20529026,m283),(2153558,m139),(16619850,m9),(8122659,m20),(4985955,m284),(2832397,m285),(10955056,m286),(2340824,m287),(5477528,m288),(8309925,m289),(2832397,m290),(2832397,m291)]
theorem lo21 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 461 ≤ x 21 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 21 461 clo21 (by decide +kernel)
private def chi21 : List (Nat × Nat) := [(30853994,m55),(28099174,m0),(9917355,m51),(5234160,m198),(21763085,m153),(14876033,m72),(3856749,m292),(550964,m58),(10468320,m97),(2754821,m226),(16528926,m270),(1928375,m293),(4683196,m294),(2754821,m295),(1928375,m296),(3856749,m297),(1928375,m298)]
theorem hi21 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 21 ≤ 482 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 21 482 chi21 (by decide +kernel)
private def clo22 : List (Nat × Nat) := [(4736842,m14),(7631579,m55),(8684211,m0),(14473684,m37),(29736842,m299),(10789474,m139),(3684211,m56),(3684211,m22),(7105263,m154),(1315789,m68),(17894737,m69),(7105263,m300)]
theorem lo22 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 487 ≤ x 22 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 22 487 clo22 (by decide +kernel)
private def chi22 : List (Nat × Nat) := [(3,m13),(6,m55),(7,m21),(3,m51),(1,m198),(4,m53),(1,m301),(1,m302)]
theorem hi22 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 22 ≤ 503 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 22 503 chi22 (by decide +kernel)
private def clo23 : List (Nat × Nat) := [(3211009,m13),(917431,m55),(4587156,m282),(9174312,m37),(13302752,m139),(16513761,m9),(9174312,m78),(1376147,m303),(6880734,m239),(6880734,m304),(6880734,m249),(5504587,m305),(16513761,m306),(11009174,m307)]
theorem lo23 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 512 ≤ x 23 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 23 512 clo23 (by decide +kernel)
private def chi23 : List (Nat × Nat) := [(44217687,m13),(3401361,m14),(32993197,m0),(13605442,m37),(28571429,m47),(4081633,m52),(3401361,m72),(16326531,m54),(31972789,m58),(18027211,m308),(3401361,m309)]
theorem hi23 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 23 ≤ 531 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 23 531 chi23 (by decide +kernel)
end LeapsInBounds.Proofs.GolombThirty.Box0
