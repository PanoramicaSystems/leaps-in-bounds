module
public import LeapsInBounds.Proofs.GolombThirty.Linear
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Box2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ends : Limits := [(0,0),(1,1),(2,4),(3,12),(26,614),(27,623),(28,628),(29,630)]
private def m0 : Nat := 0x7ffffff8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000003e000007e000007f
private def m1 : Nat := 0x7fffffffffffff0fe0fe0ff03fc07f807f803fc007f000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff
private def m2 : Nat := 0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700001c00003800003800000c000003000000e000001e000001f
private def m3 : Nat := 0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00003c00007800007800001c000007000001e000003e000003f
private def m4 : Nat := 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m5 : Nat := 0x7ffffffff87c1f07e07e03f00fc01f801f800fc003f0007e0007e0003f0000fc0001f80001f800007c00001f000007e00000fe00000ff
private def m6 : Nat := 0x7ffffc38383c0f03e03e00f003c00780078003c000f0001e0001e0000f00007c0000f800007800001c000007000001e000003e000003f
private def m8 : Nat := 0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f
private def m9 : Nat := 0x7ffffffffffc7f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00007f00000fe00001fe00001ff
private def m10 : Nat := 0x7ffffdf8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000003e000007e000007f
private def m13 : Nat := 0x7fff0c18381c0701e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f
private def m14 : Nat := 0x7ffffffffffc7f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff
private def m17 : Nat := 0x7ffffc38383c0f03e03e00f003c00780078003c000f0001e0001e0000f00007c00007800007800001c000007000001e000003e000003f
private def m20 : Nat := 0x7fff1c18381c0f01e01e007001c00380038001c00070000e0000e0000f00003c00007800003800000c000003000000e000001e000001f
private def m29 : Nat := 0x7fffffffffffff0fe0fe0ff03fc07f807f803fc00ff000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff
private def clo11 : List (Nat × Nat) := [(187878788,m0),(42424242,m1),(87878788,m3),(9090909,m4),(118181818,m5),(42424242,m6),(100000000,m8),(172727273,m9),(100000000,m10),(139393939,m13)]
theorem lo11 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 223 ≤ x 11 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 11 223 clo11 (by decide)
private def chi11 : List (Nat × Nat) := [(255555556,m0),(122222222,m2),(133333333,m3),(22222222,m4),(144444444,m5),(77777778,m9),(33333333,m17),(100000000,m13),(33333333,m20),(66666667,m14),(66666667,m29)]
theorem hi11 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 11 ≤ 224 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 11 224 chi11 (by decide)
private def clo18 : List (Nat × Nat) := [(171428571,m0),(71428571,m1),(157142857,m2),(114285714,m3),(71428571,m4),(142857143,m5),(71428571,m6),(100000000,m8),(100000000,m9),(100000000,m10)]
theorem lo18 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : 405 ≤ x 18 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectLow hx hl hh 18 405 clo18 (by decide)
private def chi18 : List (Nat × Nat) := [(405454545,m0),(9090909,m1),(40000000,m2),(165454545,m3),(190909091,m5),(198181818,m9),(36363636,m17),(289090909,m13),(36363636,m20),(63636364,m14),(63636364,m29)]
theorem hi18 {x : Fin 30 → Int} (hx : Proper x) (hf : Fixed x ends)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 630) : x 18 ≤ 406 := by
  obtain ⟨hl,hh⟩ := base_bounds x ends hf hlo hhi
  exact projectHigh hx hl hh 18 406 chi18 (by decide)
end LeapsInBounds.Proofs.GolombThirty.Box2
