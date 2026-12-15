module
public import LeapsInBounds.Proofs.GolombThirty.Bridge
public import LeapsInBounds.Proofs.GolombThirty.Close1
public import LeapsInBounds.Proofs.GolombThirty.Close2
public import LeapsInBounds.Proofs.GolombThirty.Close3
public import LeapsInBounds.Proofs.GolombThirty.Bounds0
public import LeapsInBounds.Proofs.GolombThirty.Frontier
public import LeapsInBounds.Proofs.GolombThirty.C126x491
public import LeapsInBounds.Proofs.GolombThirty.C126x492
public import LeapsInBounds.Proofs.GolombThirty.C127x490
public import LeapsInBounds.Proofs.GolombThirty.C127x491
public import LeapsInBounds.Proofs.GolombThirty.C127x493
public import LeapsInBounds.Proofs.GolombThirty.C127x494
public import LeapsInBounds.Proofs.GolombThirty.C128x489
public import LeapsInBounds.Proofs.GolombThirty.C128x490
public import LeapsInBounds.Proofs.GolombThirty.C128x492
public import LeapsInBounds.Proofs.GolombThirty.C128x493
public import LeapsInBounds.Proofs.GolombThirty.C128x494
public import LeapsInBounds.Proofs.GolombThirty.C129x488
public import LeapsInBounds.Proofs.GolombThirty.C129x489
public import LeapsInBounds.Proofs.GolombThirty.C129x491
public import LeapsInBounds.Proofs.GolombThirty.C129x492
public import LeapsInBounds.Proofs.GolombThirty.C129x493
public import LeapsInBounds.Proofs.GolombThirty.C130x488
public import LeapsInBounds.Proofs.GolombThirty.C130x490
public import LeapsInBounds.Proofs.GolombThirty.C130x491
public import LeapsInBounds.Proofs.GolombThirty.C130x492
public import LeapsInBounds.Proofs.GolombThirty.C130x496
public import LeapsInBounds.Proofs.GolombThirty.C131x489
public import LeapsInBounds.Proofs.GolombThirty.C131x490
public import LeapsInBounds.Proofs.GolombThirty.C131x491
public import LeapsInBounds.Proofs.GolombThirty.C131x495
public import LeapsInBounds.Proofs.GolombThirty.C132x488
public import LeapsInBounds.Proofs.GolombThirty.C132x489
public import LeapsInBounds.Proofs.GolombThirty.C132x490
public import LeapsInBounds.Proofs.GolombThirty.C132x494
public import LeapsInBounds.Proofs.GolombThirty.C133x488
public import LeapsInBounds.Proofs.GolombThirty.C133x489
public import LeapsInBounds.Proofs.GolombThirty.C133x493
public import LeapsInBounds.Proofs.GolombThirty.C134x488
public import LeapsInBounds.Proofs.GolombThirty.C134x492
public import LeapsInBounds.Proofs.GolombThirty.C135x491
public import LeapsInBounds.Proofs.GolombThirty.C135x500
public import LeapsInBounds.Proofs.GolombThirty.C135x501
public import LeapsInBounds.Proofs.GolombThirty.C135x502
public import LeapsInBounds.Proofs.GolombThirty.C136x490
public import LeapsInBounds.Proofs.GolombThirty.C136x499
public import LeapsInBounds.Proofs.GolombThirty.C136x500
public import LeapsInBounds.Proofs.GolombThirty.C136x501
public import LeapsInBounds.Proofs.GolombThirty.C137x498
public import LeapsInBounds.Proofs.GolombThirty.C137x499
public import LeapsInBounds.Proofs.GolombThirty.C137x500
public import LeapsInBounds.Proofs.GolombThirty.C137x502
public import LeapsInBounds.Proofs.GolombThirty.C138x497
public import LeapsInBounds.Proofs.GolombThirty.C138x498
public import LeapsInBounds.Proofs.GolombThirty.C138x499
public import LeapsInBounds.Proofs.GolombThirty.C138x501
public import LeapsInBounds.Proofs.GolombThirty.C138x503
public import LeapsInBounds.Proofs.GolombThirty.C139x496
public import LeapsInBounds.Proofs.GolombThirty.C139x497
public import LeapsInBounds.Proofs.GolombThirty.C139x498
public import LeapsInBounds.Proofs.GolombThirty.C139x500
public import LeapsInBounds.Proofs.GolombThirty.C139x502
public import LeapsInBounds.Proofs.GolombThirty.C140x495
public import LeapsInBounds.Proofs.GolombThirty.C140x496
public import LeapsInBounds.Proofs.GolombThirty.C140x497
public import LeapsInBounds.Proofs.GolombThirty.C140x499

/-!
Thirty marks require a span of at least 631. The reduction to four endpoint
patterns uses the slack in Sami Hani Badaoui's weighted distance inequality.
The remaining pattern is covered by 60 pairs of marks at indices 7 and 22.
The cell declarations prove interval bounds and cover the search by small
kernel reductions. See EmitCell for the certificate format.
-/
public section
namespace LeapsInBounds.Proofs.GolombThirty
open Partition
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def fixedPair (p : Int × Int) : Limits := (7,p.1)::(22,p.2)::Box0.ends

private theorem finish (p : Int × Int) (hp : p ∈ cells) :
    Split.Closed Hard.box (fixedPair p) := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C126x491.done
  · exact C126x492.done
  · exact C127x490.done
  · exact C127x491.done
  · exact C127x493.done
  · exact C127x494.done
  · exact C128x489.done
  · exact C128x490.done
  · exact C128x492.done
  · exact C128x493.done
  · exact C128x494.done
  · exact C129x488.done
  · exact C129x489.done
  · exact C129x491.done
  · exact C129x492.done
  · exact C129x493.done
  · exact C130x488.done
  · exact C130x490.done
  · exact C130x491.done
  · exact C130x492.done
  · exact C130x496.done
  · exact C131x489.done
  · exact C131x490.done
  · exact C131x491.done
  · exact C131x495.done
  · exact C132x488.done
  · exact C132x489.done
  · exact C132x490.done
  · exact C132x494.done
  · exact C133x488.done
  · exact C133x489.done
  · exact C133x493.done
  · exact C134x488.done
  · exact C134x492.done
  · exact C135x491.done
  · exact C135x500.done
  · exact C135x501.done
  · exact C135x502.done
  · exact C136x490.done
  · exact C136x499.done
  · exact C136x500.done
  · exact C136x501.done
  · exact C137x498.done
  · exact C137x499.done
  · exact C137x500.done
  · exact C137x502.done
  · exact C138x497.done
  · exact C138x498.done
  · exact C138x499.done
  · exact C138x501.done
  · exact C138x503.done
  · exact C139x496.done
  · exact C139x497.done
  · exact C139x498.done
  · exact C139x500.done
  · exact C139x502.done
  · exact C140x495.done
  · exact C140x496.done
  · exact C140x497.done
  · exact C140x499.done

/-- Every set of thirty natural marks with distinct positive distances has
two marks at least 631 apart. -/
theorem lower_30 : Golomb.LowerBound 30 631 := by
  refine lower_of_four_boxes ?_ box1_impossible box2_impossible box3_impossible
  intro x hx hlo hhi h0 h1 h2 h3 h26 h27 h28 h29
  have hf : Fixed x Box0.ends := by
    intro p hp
    simp only [Box0.ends, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h26
    · exact h27
    · exact h28
    · exact h29
  have hb : Search.Within x Hard.box := by
    intro i
    have hj : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 := by omega
    rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj
    · have he : i = 0 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 1 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 2 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 3 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 4 := Fin.ext hj
      subst i
      exact ⟨Box0.lo4 hx hf hlo hhi, Box0.hi4 hx hf hlo hhi⟩
    · have he : i = 5 := Fin.ext hj
      subst i
      exact ⟨Box0.lo5 hx hf hlo hhi, Box0.hi5 hx hf hlo hhi⟩
    · have he : i = 6 := Fin.ext hj
      subst i
      exact ⟨Box0.lo6 hx hf hlo hhi, Box0.hi6 hx hf hlo hhi⟩
    · have he : i = 7 := Fin.ext hj
      subst i
      exact ⟨Box0.lo7 hx hf hlo hhi, Box0.hi7 hx hf hlo hhi⟩
    · have he : i = 8 := Fin.ext hj
      subst i
      exact ⟨Box0.lo8 hx hf hlo hhi, Box0.hi8 hx hf hlo hhi⟩
    · have he : i = 9 := Fin.ext hj
      subst i
      exact ⟨Box0.lo9 hx hf hlo hhi, Box0.hi9 hx hf hlo hhi⟩
    · have he : i = 10 := Fin.ext hj
      subst i
      exact ⟨Box0.lo10 hx hf hlo hhi, Box0.hi10 hx hf hlo hhi⟩
    · have he : i = 11 := Fin.ext hj
      subst i
      exact ⟨Box0.lo11 hx hf hlo hhi, Box0.hi11 hx hf hlo hhi⟩
    · have he : i = 12 := Fin.ext hj
      subst i
      exact ⟨Box0.lo12 hx hf hlo hhi, Box0.hi12 hx hf hlo hhi⟩
    · have he : i = 13 := Fin.ext hj
      subst i
      exact ⟨Box0.lo13 hx hf hlo hhi, Box0.hi13 hx hf hlo hhi⟩
    · have he : i = 14 := Fin.ext hj
      subst i
      exact ⟨Box0.lo14 hx hf hlo hhi, Box0.hi14 hx hf hlo hhi⟩
    · have he : i = 15 := Fin.ext hj
      subst i
      exact ⟨Box0.lo15 hx hf hlo hhi, Box0.hi15 hx hf hlo hhi⟩
    · have he : i = 16 := Fin.ext hj
      subst i
      exact ⟨Box0.lo16 hx hf hlo hhi, Box0.hi16 hx hf hlo hhi⟩
    · have he : i = 17 := Fin.ext hj
      subst i
      exact ⟨Box0.lo17 hx hf hlo hhi, Box0.hi17 hx hf hlo hhi⟩
    · have he : i = 18 := Fin.ext hj
      subst i
      exact ⟨Box0.lo18 hx hf hlo hhi, Box0.hi18 hx hf hlo hhi⟩
    · have he : i = 19 := Fin.ext hj
      subst i
      exact ⟨Box0.lo19 hx hf hlo hhi, Box0.hi19 hx hf hlo hhi⟩
    · have he : i = 20 := Fin.ext hj
      subst i
      exact ⟨Box0.lo20 hx hf hlo hhi, Box0.hi20 hx hf hlo hhi⟩
    · have he : i = 21 := Fin.ext hj
      subst i
      exact ⟨Box0.lo21 hx hf hlo hhi, Box0.hi21 hx hf hlo hhi⟩
    · have he : i = 22 := Fin.ext hj
      subst i
      exact ⟨Box0.lo22 hx hf hlo hhi, Box0.hi22 hx hf hlo hhi⟩
    · have he : i = 23 := Fin.ext hj
      subst i
      exact ⟨Box0.lo23 hx hf hlo hhi, Box0.hi23 hx hf hlo hhi⟩
    · have he : i = 24 := Fin.ext hj
      subst i
      exact ⟨Box0.lo24 hx hf hlo hhi, Box0.hi24 hx hf hlo hhi⟩
    · have he : i = 25 := Fin.ext hj
      subst i
      exact ⟨Box0.lo25 hx hf hlo hhi, Box0.hi25 hx hf hlo hhi⟩
    · have he : i = 26 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 27 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 28 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩
    · have he : i = 29 := Fin.ext hj
      subst i
      exact ⟨hlo _, hhi _⟩

  have hc := cover hx h0 h1 h2 h3 h29 h28 h27 h26 (hb 7) (hb 22)
  have hf' : Fixed x (fixedPair (x 7,x 22)) := by
    intro p hp
    simp only [fixedPair,List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · rfl
    · rfl
    · exact hf p hp
  exact finish _ hc hx hb hlo hhi hf'

end LeapsInBounds.Proofs.GolombThirty
