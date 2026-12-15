module
public import LeapsInBounds.Proofs.GolombThirty.Linear
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Sum141
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def coeff : List (Fin 30 × Int) → Fin 30 → Int
  | [], _ => 0
  | (j,q)::r, k => (if k = j then q else 0) + coeff r k
private def eval (x : Fin 30 → Int) : List (Fin 30 × Int) → Int
  | [] => 0
  | (j,q)::r => q*x j + eval x r
private theorem eval_eq (x : Fin 30 → Int) (l : List (Fin 30 × Int)) :
    dot x (coeff l) = eval x l := by
  induction l with
  | nil => simp [dot, coeff, eval]
  | cons p r ih =>
    obtain ⟨j,q⟩ := p
    simpa [dot, coeff, eval, add_mul, Finset.sum_add_distrib, ite_mul, Fintype.sum_ite_eq'] using
      congrArg (fun v : Int => q*x j + v) ih
private theorem sparse_lower {x : Fin 30 → Int} (hx : Proper x) (c : List (Nat × Nat))
    (l : List (Fin 30 × Int)) (h : ∀ i, lhs (unpack c) i = coeff l i) :
    rhs (unpack c) ≤ eval x l := by
  have H := cuts_sound hx (unpack c) (by
    apply List.all_eq_true.mpr; intro p hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact usable_submask _ combinations30_ok _)
  rw [← eval_eq, ← funext h]
  exact H

private def cuts0 : List (Nat × Nat) := [(15,0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00003c00007800007800001c000007000001e000003e000003f),(27,0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f),(44,0x7ffffff8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000001e000003e000003f),(25,0x7ffffffff87c1f07e07e03f00fc01f801f800fc003f0007e0007e0003f0000fc0001f80001f800007c00001f000007e00000fe00000ff),(5,0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700001c00003800003800000c000003000000e000001e000001f),(17,0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00007c00007800007800001c000007000001e000003e000003f),(10,0x7fffffffffffff1fe0fe0ff03fc07f807f803fc00ff000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff),(17,0x7ffffffffffc3f07e0fe07f01fc03f803f801fc007f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff),(16,0x7fff0c18381c0701e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f),(7,0x7fffffffffffff0fe0fe0ff03fc07f807f803fc00ff000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff),(9,0x7ffffffffffc3f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff)]
private def terms0 : List (Fin 30 × Int) := [(0,-1300),(1,-916),(2,-532),(3,-192),(7,-176),(10,17),(19,17),(26,202),(27,576),(28,960),(29,1344)]
private theorem cols0 : ∀ i, lhs (unpack cuts0) i = coeff terms0 i := by decide
private theorem rhs0 : rhs (unpack cuts0) = 1913546 := by decide
private def cuts1 : List (Nat × Nat) := [(12,0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00003c00007800007800001c000007000001e000003e000003f),(6,0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f),(43,0x7ffffff8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000001e000003e000003f),(5,0x7fffffffffffff0fe0fe0ff03fc07f807f803fc007f000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff),(20,0x7ffffffff87c1f07e07e03f00fc01f801f800fc003f0007e0007e0003f0000fc0001f80001f800007c00001f000007e00000fe00000ff),(26,0x7ffffffffffc7f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff),(15,0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700001c00003800003800000c000003000000e000001e000001f),(11,0x7ffffc38383c0f01e03e00f003c00780078003c000f0001e0001e0000f00007c00007800007800001c000007000001e000003e000003f),(20,0x7fff0c18381c0701e00e007001c00380038001c00070000e0000e0000700003c00003800003800000c000003000000e000001e000001f),(6,0x7fffffffffffff1fe0fe0ff03fc07f807f803fc007f000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff)]
private def terms1 : List (Fin 30 × Int) := [(0,-1105),(1,-777),(2,-449),(3,-164),(7,-135),(10,-13),(19,-13),(26,196),(27,492),(28,820),(29,1148)]
private theorem cols1 : ∀ i, lhs (unpack cuts1) i = coeff terms1 i := by decide
private theorem rhs1 : rhs (unpack cuts1) = 1633769 := by decide
/-- In outer shape H0, the eighth mark from zero cannot be 141. -/
theorem impossible {x : Fin 30 → Int} (hx : Proper x)
    (h0 : x 0 = 0)
    (h1 : x 1 = 1)
    (h2 : x 2 = 4)
    (h3 : x 3 = 10)
    (h7 : x 7 = 141)
    (h26 : x 26 = 615)
    (h27 : x 27 = 623)
    (h28 : x 28 = 628)
    (h29 : x 29 = 630)
    : False := by
  have t0 := sparse_lower hx cuts0 terms0 cols0
  rw [rhs0] at t0
  simp only [terms0, eval, h0, h1, h2, h3, h7, h26, h27, h28, h29] at t0
  have t1 := sparse_lower hx cuts1 terms1 cols1
  rw [rhs1] at t1
  simp only [terms1, eval, h0, h1, h2, h3, h7, h26, h27, h28, h29] at t1
  have band : x 10 + x 19 = 627 ∨ x 10 + x 19 = 628 ∨ x 10 + x 19 = 629 ∨ x 10 + x 19 = 630 ∨ x 10 + x 19 = 631 ∨ x 10 + x 19 = 632 ∨ x 10 + x 19 = 633 := by omega
  rcases band with H | H | H | H | H | H | H
  · have hh := hx.unique 2 10 19 27 (by decide) (by decide) (by omega)
    exact (by decide : (2 : Fin 30) ≠ 19) hh.1
  · have hh := hx.unique 0 10 19 28 (by decide) (by decide) (by omega)
    exact (by decide : (0 : Fin 30) ≠ 19) hh.1
  · have hh := hx.unique 1 10 19 28 (by decide) (by decide) (by omega)
    exact (by decide : (1 : Fin 30) ≠ 19) hh.1
  · have hh := hx.unique 0 10 19 29 (by decide) (by decide) (by omega)
    exact (by decide : (0 : Fin 30) ≠ 19) hh.1
  · have hh := hx.unique 1 10 19 29 (by decide) (by decide) (by omega)
    exact (by decide : (1 : Fin 30) ≠ 19) hh.1
  · have hh := hx.unique 2 10 19 28 (by decide) (by decide) (by omega)
    exact (by decide : (2 : Fin 30) ≠ 19) hh.1
  · have hh := hx.unique 3 10 19 27 (by decide) (by decide) (by omega)
    exact (by decide : (3 : Fin 30) ≠ 19) hh.1
end LeapsInBounds.Proofs.GolombThirty.Sum141
