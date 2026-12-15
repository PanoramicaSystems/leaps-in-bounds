module
public import LeapsInBounds.Proofs.GolombThirty.Board

/-! Keep individual kernel reductions small. A node can either check a bitset
guide directly or require one separately proved theorem for every live child. -/
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Split

def Closed (b : Search.Box) (ps : Limits) : Prop :=
  ∀ {x : Fin 30 → Int}, Proper x → Search.Within x b →
    (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 630) → Fixed x ps → False

theorem leaf {b : Search.Box} {ps : Limits} (g : Nat)
    (h : Board.guided b ps g = 1) : Closed b ps := by
  intro x hx hb hl hh hf
  exact Board.impossible hx hb hl hh hf h

def options (b : Search.Box) (ps : Limits) (i : Fin 30) : List Int :=
  let s := Board.seed ps
  (Search.values (b i).1 (b i).2).filter fun v =>
    !(s.forbidden.testBit v.toNat) && !(s.sums.testBit (v.toNat + v.toNat))

theorem join {b : Search.Box} {ps : Limits} (i : Fin 30)
    (hi : i ∉ ps.map Prod.fst) (vs : List Int)
    (cover : options b ps i = vs)
    (children : ∀ v ∈ vs, Closed b ((i,v)::ps)) : Closed b ps := by
  intro x hx hb hl hh hf
  have hv : x i = (x i).toNat := by have := hl i; omega
  have ok := Board.live hx (Board.seed_valid ps hf hl hh).1 hi hv
  have hm : x i ∈ vs := by
    rw [← cover]
    refine List.mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨h1,h2⟩ := hb i
      refine List.mem_map.mpr ⟨(x i - (b i).1).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
    · simp [ok.1,ok.2]
  refine children (x i) hm hx hb hl hh ?_
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rfl
  · exact hf p hp
end LeapsInBounds.Proofs.GolombThirty.Split
