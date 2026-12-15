module
public import LeapsInBounds.Proofs.GolombThirty.Linear
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-!
# Possible ends at length 630

The unspent slack in Badaoui's weighted identity is only 2838. Its three
endpoint rows force the endpoint gaps to sum to 3 and tightly bound the
next two marks on either side. Enumerating these six offsets uses only
the twelve distinct differences within the two groups of four marks.
-/
public section
namespace LeapsInBounds.Proofs.GolombThirty
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

private def coeff : Limits → Fin 30 → Int
  | [], _ => 0
  | (i,a)::r, k => (if k=i then a else 0) + coeff r k

private def expression (x : Fin 30 → Int) : Limits → Int
  | [] => 0
  | (i,a)::r => a*x i + expression x r

private theorem eval_coeff (x : Fin 30 → Int) (s : Limits) :
    dot x (coeff s) = expression x s := by
  induction s with
  | nil => simp [dot, coeff, expression]
  | cons p s ih =>
    obtain ⟨i,a⟩ := p
    unfold dot at *
    simp only [coeff, add_mul, Finset.sum_add_distrib, ih, expression]
    congr 1
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro k _ h
      simp [h]

private theorem sparse_rank {x : Fin 30 → Int} (hx : Proper x)
    (r : List (Nat × Nat)) (c : Limits) (v : Int)
    (h₁ : rhs (unpack r) = v)
    (h₂ : ∀ i, lhs (unpack r) i = coeff c i) : v ≤ expression x c := by
  have h := cuts_sound hx (unpack r) (by
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact usable_submask _ combinations30_ok _)
  rw [h₁, funext h₂, eval_coeff] at h
  exact h

private def bulkTerms : List (Nat × Nat) :=
  [(148, 0x7ffffff8783c1f03e03e01f007c00f800f8007c001f0003e0003e0001f00007c0000f80000f800003c00000f000003e000007e000007f),
   (57, 0x7fffffffffffff0fe0fe0ff03fc07f807f803fc007f000fe001fe000ff0003fc0007f80007f80001fc00007f00001fe00003fe00003ff),
   (159, 0x7fff0c18381c0700e00e007001c00380038001c00070000e0000e0000700001c00003800003800000c000003000000e000001e000001f),
   (87, 0x7ffffc38383c0f01e01e00f003c00780078003c000f0001e0001e0000f00003c00007800007800001c000007000001e000003e000003f),
   (14, 0x7ffffffffffc3f07e0fe07f01fc03f803f800fc003f0007e000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff),
   (43, 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc007f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff),
   (93, 0x7ffffffff87c1f07e07e03f00fc01f801f800fc003f0007e0007e0003f0000fc0001f80001f800007c00001f000007e00000fe00000ff),
   (43, 0x7ffffc38383c0f03e03e00f003c00780078003c000f0001e0001e0000f00007c0000f800007800001c000007000001e000003e000003f),
   (35, 0x7ffffffffffc3f07e0fe07f01fc03f803f801fc003f000fe000fe0007f0001fc0003f80003f80000fc00003f00000fe00001fe00001ff)]

theorem bulk_bound {x : Fin 30 → Int} (hx : Proper x) :
    6792594 ≤ (-4753)*x 0 + ((-3395)*x 1 + ((-2037)*x 2 + ((-679)*x 3 + ((679)*x 26 + ((2037)*x 27 + ((3395)*x 28 + ((4753)*x 29 + 0))))))) :=
  sparse_rank hx bulkTerms [(0, -4753), (1, -3395), (2, -2037), (3, -679), (26, 679), (27, 2037), (28, 3395), (29, 4753)] 6792594
    (by decide) (by decide)

private def sixTerms : List (Nat × Nat) :=
  [(1, 0x7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000003)]

theorem six_bound {x : Fin 30 → Int} (hx : Proper x) :
    21 ≤ (-2)*x 0 + ((2)*x 2 + ((-2)*x 27 + ((2)*x 29 + 0))) :=
  sparse_rank hx sixTerms [(0, -2), (2, 2), (27, -2), (29, 2)] 21
    (by decide) (by decide)

private def eightTerms : List (Nat × Nat) :=
  [(1, 0x7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000020000003)]

theorem eight_bound {x : Fin 30 → Int} (hx : Proper x) :
    36 ≤ (-2)*x 0 + ((1)*x 2 + ((1)*x 3 + ((-1)*x 26 + ((-1)*x 27 + ((2)*x 29 + 0))))) :=
  sparse_rank hx eightTerms [(0, -2), (2, 1), (3, 1), (26, -1), (27, -1), (29, 2)] 36
    (by decide) (by decide)

private def twoTerms : List (Nat × Nat) :=
  [(1, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)]

theorem two_bound {x : Fin 30 → Int} (hx : Proper x) :
    3 ≤ (-1)*x 0 + ((1)*x 1 + ((-1)*x 28 + ((1)*x 29 + 0))) :=
  sparse_rank hx twoTerms [(0, -1), (1, 1), (28, -1), (29, 1)] 3
    (by decide) (by decide)



end LeapsInBounds.Proofs.GolombThirty
