module
public import LeapsInBounds.Proofs.GolombThirty.Linear
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ends : Limits := [(0,0),(1,1),(2,7),(3,11),(26,616),(27,625),(28,628),(29,630)]
private def m0 : Nat := 0x7ffffff8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000003e000007e000007f
private def m1 : Nat := 0x7fffffffffffff0fe0fe0ff03fc07f807f803fc007f000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff
private def m2 : Nat := 0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700001c00003800003800000c000003000000e000001e000001f
private def m3 : Nat := 0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00003c00007800007800001c000007000001e000003e000003f
private def m4 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m7 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00007f00000fe00001fe00001ff
private def m8 : Nat := 0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f
private def m10 : Nat := 0x7ffffdf8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000003e000007e000007f
private def m11 : Nat := 0x7fff0c18381c0f01e01e007001c00380038001c00070000e0000e0000f00003c00007800003800000c000003000000e000001e000001f
private def m13 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m14 : Nat := 0x7ffffffff87c1f07e07e03f00fc01f801f800fc003f0007e0007e0003f0000fc0001f80001f800007c00001f000007e00000fe00000ff
private def m15 : Nat := 0x7ffffc38383c0f03e03e00f003c00780078003c000f0001e0001e0000f00007c0000f800007800001c000007000001e000003e000003f
private def m17 : Nat := 0x7ffffffffffc7f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m18 : Nat := 0x7fff0c18381c0701e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f
private def m19 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc003f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m32 : Nat := 0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00007c00007800007800001c000007000001e000003e000003f
private def m33 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m35 : Nat := 0x7ffffffffbfc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m36 : Nat := 0x7ffffffff9fc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m37 : Nat := 0x7ffffffffbfc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00000fe00000ff
private def m38 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00000fe00000ff
private def m39 : Nat := 0x7ffffc38383c0f03e03e00f003c00780078003c000f0001e0001e0000f00007c00007800007800001c000007000001e000003e000003f
private def m43 : Nat := 0x7fffffffffffff0fe0fe0ff03fc07f807f803fc00ff000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff
private def m44 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f800fc003f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m45 : Nat := 0x7ffffff8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000003e000007e000003f
private def m46 : Nat := 0x7ffffc38383c0f01e03e00f003c00780078003c000f0001e0001e0000f00003c00007800007800001c000007000001e000003e000003f
private def m75 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc003f000fe000fe0007f0001fc0003f80003f80000fc00007f00000fe00001fe00001ff
private def m79 : Nat := 0x7fff0c18381c0701e01e007001c00380038001c00070000e0000e0000f00003c00007800003800000c000003000000e000001e000001f
private def m80 : Nat := 0x7ffffffff8fc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00000fe00000ff
private def clo9 : List (Nat × Nat) := [(151162791,m0),(53488372,m1),(186046512,m2),(139534884,m3),(76744186,m14),(83720930,m19),(6976744,m35),(46511628,m36)]
theorem lo9 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 178 ≤ x 9 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 9 178 clo9 (by decide)
private def chi9 : List (Nat × Nat) := [(286666667,m0),(86666667,m1),(186666667,m2),(200000000,m3),(120000000,m13),(140000000,m14),(120000000,m18),(73333333,m37),(13333333,m38)]
theorem hi9 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 9 ≤ 183 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 9 183 chi9 (by decide)
private def clo10 : List (Nat × Nat) := [(156521739,m0),(69565217,m1),(160869565,m2),(86956522,m3),(21739130,m4),(108695652,m14),(52173913,m7),(47826087,m32),(47826087,m10),(52173913,m18),(47826087,m33)]
theorem lo10 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 195 ≤ x 10 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 10 195 clo10 (by decide)
private def chi10 : List (Nat × Nat) := [(271428571,m0),(71428571,m1),(157142857,m2),(114285714,m3),(71428571,m13),(142857143,m14),(71428571,m15),(100000000,m17),(100000000,m18)]
theorem hi10 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 10 ≤ 200 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 10 200 chi10 (by decide)
private def clo12 : List (Nat × Nat) := [(57971014,m0),(28019324,m1),(88405797,m2),(18840580,m4),(62318841,m14),(30917874,m7),(69082126,m32),(69082126,m10),(9178744,m11),(21739130,m18),(30917874,m44)]
theorem lo12 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 246 ≤ x 12 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 12 246 clo12 (by decide)
private def chi12 : List (Nat × Nat) := [(275510204,m0),(100000000,m1),(187755102,m2),(153061224,m3),(81632653,m13),(163265306,m14),(44897959,m45),(55102041,m17),(136734694,m18),(55102041,m33),(44897959,m46)]
theorem hi12 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 12 ≤ 252 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 12 252 chi12 (by decide)
private def clo17 : List (Nat × Nat) := [(163636364,m0),(100000000,m1),(284090909,m2),(90909091,m3),(147727273,m14),(150000000,m19),(97727273,m32),(97727273,m10),(2272727,m44),(2272727,m75)]
theorem lo17 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 377 ≤ x 17 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 17 377 clo17 (by decide)
private def chi17 : List (Nat × Nat) := [(138095238,m0),(52380952,m1),(171428571,m2),(38095238,m3),(100000000,m14),(52380952,m15),(42857143,m45),(57142857,m17),(4761905,m18),(57142857,m33),(42857143,m46)]
theorem hi17 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 17 ≤ 383 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 17 383 chi17 (by decide)
private def clo19 : List (Nat × Nat) := [(96946565,m0),(9923664,m2),(52671756,m3),(19083969,m13),(61068702,m14),(65648855,m7),(34351145,m8),(34351145,m10),(11450382,m39),(11450382,m79),(61832061,m18),(22900763,m43)]
theorem lo19 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 428 ≤ x 19 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 19 428 clo19 (by decide)
private def chi19 : List (Nat × Nat) := [(222807018,m0),(75438596,m1),(168421053,m2),(128070175,m3),(36842105,m4),(126315789,m14),(38596491,m15),(100000000,m17),(61403509,m18)]
theorem hi19 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 19 ≤ 432 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 19 432 chi19 (by decide)
private def clo20 : List (Nat × Nat) := [(209756098,m0),(63414634,m1),(136585366,m2),(146341463,m3),(87804878,m13),(102439024,m14),(36585366,m36),(87804878,m18),(26829268,m80)]
theorem lo20 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 447 ≤ x 20 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 20 447 clo20 (by decide)
private def chi20 : List (Nat × Nat) := [(151162791,m0),(53488372,m1),(186046512,m2),(139534884,m3),(3488372,m4),(76744186,m14),(83720930,m19),(50000000,m38)]
theorem hi20 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 20 ≤ 452 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 20 452 chi20 (by decide)
end LeapsInBounds.Proofs.GolombThirty.Box3
