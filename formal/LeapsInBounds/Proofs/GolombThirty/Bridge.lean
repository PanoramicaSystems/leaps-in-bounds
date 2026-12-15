module
public import LeapsInBounds.Proofs.GolombThirty.Endpoints
import Mathlib.Data.Fin.Rev

@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty

def mirror (x : Fin 30 → Int) (i : Fin 30) : Int := 630 - x i.rev

theorem mirror_proper {x : Fin 30 → Int} (hx : Proper x) : Proper (mirror x) := by
  constructor
  · intro i j hij
    have h := hx.mono (Fin.rev_lt_rev.mpr hij)
    unfold mirror; omega
  · intro i j k l hij hkl h
    unfold mirror at h
    obtain ⟨h₁,h₂⟩ := hx.unique j.rev i.rev l.rev k.rev
      (Fin.rev_lt_rev.mpr hij) (Fin.rev_lt_rev.mpr hkl) (by omega)
    exact ⟨Fin.rev_injective h₂, Fin.rev_injective h₁⟩

def NoBox (a b c u v w : Int) : Prop :=
  ∀ {x : Fin 30 → Int}, Proper x → (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 630) →
    x 0 = 0 → x 1 = a → x 2 = b → x 3 = c →
    x 26 = u → x 27 = v → x 28 = w → x 29 = 630 → False

theorem lower_of_four_boxes (hA : NoBox 1 4 10 615 623 628)
    (hB : NoBox 1 4 10 612 623 628) (hC : NoBox 1 4 12 614 623 628)
    (hD : NoBox 1 7 11 616 625 628) : Golomb.LowerBound 30 631 := by
  intro s hs hg
  let a := s.orderEmbOfFin hs
  let x (i : Fin 30) : Int := (a i : Int) - (a 0 : Int)
  have hx : Proper x := by
    constructor
    · intro i j hij
      have h := a.strictMono hij
      dsimp [x]; omega
    · intro i j k l hij hkl he
      have h1 := a.strictMono hij
      have h2 := a.strictMono hkl
      dsimp [x] at he
      have hn : a j - a i = a l - a k := by omega
      obtain ⟨h3,h4⟩ := hg _ (s.orderEmbOfFin_mem hs i) _ (s.orderEmbOfFin_mem hs j)
        _ (s.orderEmbOfFin_mem hs k) _ (s.orderEmbOfFin_mem hs l) h1 h2 hn
      exact ⟨a.injective h3,a.injective h4⟩
  refine ⟨a 0,s.orderEmbOfFin_mem hs 0,a 29,s.orderEmbOfFin_mem hs 29,?_⟩
  by_contra! tooShort
  have h0 : x 0 = 0 := by simp [x]
  have hL : x 29 - x 0 ≤ 630 := by dsimp [x]; omega
  obtain ⟨hsize,he⟩ := endpoint_shapes hx hL
  have h29 : x 29 = 630 := by omega
  have hlo (i : Fin 30) : 0 ≤ x i := by
    have h := hx.mono.monotone (show (0 : Fin 30) ≤ i from Fin.zero_le i)
    omega
  have hhi (i : Fin 30) : x i ≤ 630 := by
    have h := hx.mono.monotone (show i ≤ (29 : Fin 30) from Fin.le_last i)
    omega
  have hlo' (i : Fin 30) : 0 ≤ mirror x i := by have := hhi i.rev; unfold mirror; omega
  have hhi' (i : Fin 30) : mirror x i ≤ 630 := by have := hlo i.rev; unfold mirror; omega
  simp only [endShapes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he|he|he|he|he|he|he|he
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    exact hA hx hlo hhi h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h29
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    exact hB hx hlo hhi h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h29
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    exact hC hx hlo hhi h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h29
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    exact hD hx hlo hhi h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h29
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    apply hA (mirror_proper hx) hlo' hhi' <;> unfold mirror <;>
      first | change 630 - x 29 = _; omega | change 630 - x 28 = _; omega | change 630 - x 27 = _; omega | change 630 - x 26 = _; omega | change 630 - x 3 = _; omega | change 630 - x 2 = _; omega | change 630 - x 1 = _; omega | change 630 - x 0 = _; omega
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    apply hB (mirror_proper hx) hlo' hhi' <;> unfold mirror <;>
      first | change 630 - x 29 = _; omega | change 630 - x 28 = _; omega | change 630 - x 27 = _; omega | change 630 - x 26 = _; omega | change 630 - x 3 = _; omega | change 630 - x 2 = _; omega | change 630 - x 1 = _; omega | change 630 - x 0 = _; omega
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    apply hC (mirror_proper hx) hlo' hhi' <;> unfold mirror <;>
      first | change 630 - x 29 = _; omega | change 630 - x 28 = _; omega | change 630 - x 27 = _; omega | change 630 - x 26 = _; omega | change 630 - x 3 = _; omega | change 630 - x 2 = _; omega | change 630 - x 1 = _; omega | change 630 - x 0 = _; omega
  · simp only [offsets, List.cons.injEq, and_true] at he
    rcases he with ⟨h1,h2,h3,h4,h5,h6⟩
    have lo1 := hlo 1
    have lo2 := hlo 2
    have lo3 := hlo 3
    have hi26 := hhi 26
    have hi27 := hhi 27
    have hi28 := hhi 28
    apply hD (mirror_proper hx) hlo' hhi' <;> unfold mirror <;>
      first | change 630 - x 29 = _; omega | change 630 - x 28 = _; omega | change 630 - x 27 = _; omega | change 630 - x 26 = _; omega | change 630 - x 3 = _; omega | change 630 - x 2 = _; omega | change 630 - x 1 = _; omega | change 630 - x 0 = _; omega

end LeapsInBounds.Proofs.GolombThirty
