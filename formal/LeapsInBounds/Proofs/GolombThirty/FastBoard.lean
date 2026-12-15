module
public import LeapsInBounds.Proofs.GolombThirty.Split

/-!
Kernel-oriented replay of Board's five-bit, descending-order branch guides.
Reflecting every coordinate exchanges highest and lowest set bits. A lookup
suggests a bit to clear, but success requires the mask to become empty. The
lookup needs no separate correctness hypothesis. Each row of the packed box
reserves 631 consecutive bits and contains all allowable reflected positions.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.FastBoard
open Board

def reflect (x : Idx → Int) (i : Idx) : Int := 630 - x i

def pack (b : Search.Box) : List Idx → Nat
  | [] => 0
  | i :: is =>
    let lo := (630 - (b i).2).toNat
    let hi := (630 - (b i).1).toNat
    let run := Nat.sub (Nat.shiftLeft 1 (hi + 1 - lo)) 1
    Nat.lor (Nat.shiftLeft run (631 * i.val + lo)) (pack b is)

def row (t i : Nat) : Nat :=
  Nat.land (Nat.shiftRight t (Nat.mul i 631)) (Nat.sub (Nat.shiftLeft 1 631) 1)

theorem pack_bit {b : Search.Box} {i : Idx} {v : Nat}
    (hlo : 630 - (b i).2 ≤ (v : Int)) (hhi : (v : Int) ≤ 630 - (b i).1)
    {is : List Idx} (h : i ∈ is) : (pack b is).testBit (631 * i.val + v) = true := by
  induction is with
  | nil => simp at h
  | cons j js ih =>
    change ((((1 <<< ((630 - (b j).1).toNat + 1 - (630 - (b j).2).toNat)) - 1) <<<
      (631 * j.val + (630 - (b j).2).toNat)) ||| pack b js).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · left
      rw [Nat.shiftLeft_eq 1, Nat.one_mul]
      simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
        decide_eq_true_eq]
      omega
    exact Or.inr (ih h)

set_option exponentiation.threshold 631 in
theorem row_bit {b : Search.Box} {i : Idx} {v f : Nat}
    (hlo : 630 - (b i).2 ≤ (v : Int)) (hhi : (v : Int) ≤ 630 - (b i).1)
    (hle : v ≤ 630) (hlive : f.testBit v = false) :
    let mask := row (pack b (List.finRange 30)) i.val
    (Nat.xor mask (Nat.land mask f)).testBit v = true := by
  let t := pack b (List.finRange 30)
  change ((t >>> (i.val * 631) &&& ((1 <<< 631) - 1)) ^^^
      ((t >>> (i.val * 631) &&& ((1 <<< 631) - 1)) &&& f)).testBit v = true
  rw [Nat.shiftLeft_eq 1, Nat.one_mul]
  have h := pack_bit hlo hhi (is := List.finRange 30) (by simp)
  simp only [Nat.testBit_xor, Nat.testBit_and, hlive, Bool.and_false, Bool.xor_false,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · convert h using 2; omega
  · omega

/-- The table stores v in slot (2^v mod 653), using ten bits per slot.
Only the scan's explicit exhaustion check is used in the soundness proof. -/
def pick (m : Nat) : Nat :=
  let least := Nat.xor m (Nat.land m (Nat.sub m 1))
  Nat.land (Nat.shiftRight 0x14651c75521d71da4252630760001dc9890d06528cb8c57676571000001e2682655f9111141e6252daf330478ca395de53768715c84300035000da1e4b29a4002685458085914a544954420f798ca0531296c039335a7120138cc5e8e9975e0f09502876c8e1c8005cd5c11040001510d9940019136e071ea292ccde9a8640025d26e021560a5861621968918ac2987d44d82555c74252e3e22c9906d2845a535fe4a8b66c6720e9f0338ba6a0e112409051d28d1a217e6d8ede9661f65e5b53c467955200a60f770e823c001ce40001045d2765766011651104d8000835489e0dc11654260003e64a053725b821661edc58a8582d1ee37dd09adf41960d00102978d62702480d64159ce82cd4588d285e1921c1d5a61b91cc62b48929d9d1f81f450be60d6b559e37221d429194be493e5438b4c8995ac1b8af2892616c8b53a267fca94adfb2dd9f6c8e59cc800edc27c42133cc32ed166a623388c01284d029850553674d6d8d45068d581817e9b9e58f00d7a9ca6653f7de1f5e9886d90c3c98c1a11b95818485310a82f8424b775393a4fb241ba001451d1d69062f00097414ca5d5700026757910985ae11a389487010834364b100053210a454cf627d280e1a60485d658ef09c8d0015b0fd5064d9081a2837463972018261559cab1f1817192d8ac6c165fd2d6717bcb938008745a19b1e87d5b41991f838e70023f40e7597e5035c82274100943d8125a595c415ded73df3831013542358dcd34cd18601c868c52219c078bd5a9e2871189214231dab2b92522a252a1fa678e41fdc1080c2456222fc4c611355b04f55d7d7900c7253e8798742d8b468174c02e929383e9b9511d58b8963256f9990f6b6371bc332c05228cf549da5170ee2315a53d8f89c62802142a9804b06b7f2702e007681e76cd1e39a3e9d24f2040f0f25970dec7c900089cc3401b3119b2f1e145d416a924891f938dc03062112d341397c02d3d6198a0582d4ddb8750955b90e8d832144f4690ed5658e186135fc6a9bc067991d8f64e03a587acff72c1a669e0501237e1bf881335ed3c6242c6dc94434313ccec636121a4054724d95cfe065df489be4c93b0ac930c0eb84404930fd779bd4e8923a8033f1bc244026ec0100000 (Nat.mul (Nat.mod least 653) 10)) 1023

def init : Limits → State
  | [] => empty
  | (_,v)::ps => put (init ps) (630-v).toNat

noncomputable def scan' (step : Nat → Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun m g => bif Nat.beq m 0 then g else 0)
    (fun _ nxt m g =>
      bif Nat.beq m 0 then g else
      let v := pick m
      let g' := step v g
      bif Nat.beq g' 0 then 0 else nxt (Nat.xor m (Nat.shiftLeft 1 v)) g')

theorem scan_hit' {step : Nat → Nat → Nat} {fuel m g v : Nat}
    (h : scan' step fuel m g ≠ 0) (hv : m.testBit v = true) :
    ∃ g', step v g' ≠ 0 := by
  have ne : m ≠ 0 := by intro e; simp [e] at hv
  induction fuel generalizing m g with
  | zero =>
    change (bif Nat.beq m 0 then g else 0) ≠ 0 at h
    have h0 : Nat.beq m 0 = false := by change (m == 0) = false; simp [ne]
    simp [h0] at h
  | succ fuel ih =>
    change (bif Nat.beq m 0 then g else
      bif Nat.beq (step (pick m) g) 0 then 0 else
      scan' step fuel (m ^^^ (1 <<< pick m)) (step (pick m) g)) ≠ 0 at h
    have h0 : Nat.beq m 0 = false := by change (m == 0) = false; simp [ne]
    have hn : step (pick m) g ≠ 0 := by intro e; simp [e,h0] at h
    have h1 : Nat.beq (step (pick m) g) 0 = false := by change (_ == 0) = false; simp [hn]
    simp only [h0,h1,Bool.cond_false] at h
    by_cases eq : v = pick m
    · exact ⟨g,eq.symm ▸ hn⟩
    have hv' : (m ^^^ (1 <<< pick m)).testBit v = true := by
      rw [Nat.testBit_xor, hv, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (Ne.symm eq)]
      rfl
    exact ih h hv' (by intro e; simp [e] at hv')

noncomputable def visit' (table : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ _ _ => 0)
    (fun _ nxt ms rs ss ds fs seen g =>
      let i := Nat.mod (Nat.land g 31) 30
      let bit := Nat.shiftLeft 1 i
      let mask := row table i
      bif Nat.beq (Nat.land seen bit) 0 then
        scan' (fun v code =>
          let u := Nat.sub 630 v
          let w := Nat.add v v
          bif Nat.beq (Nat.land (Nat.shiftRight ss w) 1) 0 then
            nxt (Nat.lor ms (Nat.shiftLeft 1 v))
                (Nat.lor rs (Nat.shiftLeft 1 u))
                (Nat.lor (Nat.lor ss (Nat.shiftLeft ms v)) (Nat.shiftLeft 1 w))
                (Nat.lor (Nat.lor ds (Nat.shiftLeft ms u)) (Nat.shiftLeft rs v))
                (Nat.lor (Nat.lor (Nat.lor fs (Nat.shiftRight ss v)) (Nat.shiftRight ds u))
                  (Nat.shiftRight (Nat.shiftLeft rs w) 630))
                (Nat.lor seen bit) code
          else code)
          32 (Nat.xor mask (Nat.land mask fs)) (Nat.shiftRight g 5)
      else 0)

noncomputable def guided (b : Search.Box) (ps : Limits) (g : Nat) : Nat :=
  let s := init ps
  visit' (pack b (List.finRange 30)) 23 s.marks s.reflected s.sums s.differences s.forbidden (used ps) g

variable {x : Idx → Int} {p : List Idx} {s : State}

theorem reflected_live (hx : Proper x) (hs : Valid (reflect x) p s) {a : Idx}
    (ha : a ∉ p) {v : Nat} (hv : reflect x a = v) :
    s.forbidden.testBit v = false ∧ s.sums.testBit (v+v) = false := by
  unfold reflect at hv
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro h
  · obtain ⟨i,hi,j,hj,k,_,he⟩ := hs.forbidden _ h
    unfold reflect at he
    rcases sidon hx i j k a (by omega) with rfl | rfl
    · exact ha hi
    · exact ha hj
  · obtain ⟨i,hi,j,hj,he⟩ := hs.sums _ h
    unfold reflect at he
    rcases sidon hx i j a a (by omega) with rfl | rfl
    · exact ha hi
    · exact ha hj

theorem unused_bit {seen i : Nat} (h : Nat.beq (Nat.land seen (Nat.shiftLeft 1 i)) 0 = true) :
    seen.testBit i = false := by
  change ((seen &&& (1 <<< i)) == 0) = true at h
  have ho := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp h)
  simpa using ho

theorem free_bit {ss w : Nat} (h : ss.testBit w = false) :
    Nat.beq (Nat.land (Nat.shiftRight ss w) 1) 0 = true := by
  unfold Nat.testBit at h
  change (((ss >>> w) &&& 1) == 0) = true
  rw [Nat.and_comm]
  simpa using h

theorem visit_sound' {b : Search.Box} {fuel seen g : Nat}
    (hx : Proper x) (hb : Search.Within x b)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630)
    (hs : Valid (reflect x) p s) (hv : Seen p seen)
    (h : visit' (pack b (List.finRange 30)) fuel s.marks s.reflected s.sums
      s.differences s.forbidden seen g ≠ 0) : False := by
  induction fuel generalizing p s seen g with
  | zero => exact h rfl
  | succ fuel ih =>
    let i : Idx := ⟨Nat.mod (Nat.land g 31) 30, Nat.mod_lt _ (by decide)⟩
    let v := (reflect x i).toNat
    have he : reflect x i = v := by have := hh i; dsimp [v,reflect]; omega
    have hle : v ≤ 630 := by have := hl i; dsimp [v,reflect]; omega
    let table := pack b (List.finRange 30)
    let bit := Nat.shiftLeft 1 i.val
    let mask := row table i.val
    change (bif Nat.beq (Nat.land seen bit) 0 then
      scan' (fun w code =>
        let t := put s w
        bif Nat.beq (Nat.land (Nat.shiftRight s.sums (w+w)) 1) 0 then
          visit' table fuel t.marks t.reflected t.sums t.differences t.forbidden
            (Nat.lor seen bit) code
        else code)
        32 (Nat.xor mask (Nat.land mask s.forbidden)) (Nat.shiftRight g 5)
      else 0) ≠ 0 at h
    cases hg : Nat.beq (Nat.land seen bit) 0 with
    | false => rw [hg] at h; exact h rfl
    | true =>
      rw [hg,Bool.cond_true] at h
      have hi : i ∉ p := by
        intro hip
        have hz : seen.testBit i.val = false := unused_bit hg
        rw [hv _ hip] at hz
        contradiction
      obtain ⟨h1,h2⟩ := reflected_live hx hs hi he
      have hmem := row_bit (b := b) (i := i) (v := v)
        (by rw [← he]; unfold reflect; have := (hb i).2; omega)
        (by rw [← he]; unfold reflect; have := (hb i).1; omega) hle h1
      obtain ⟨code,hcode⟩ := scan_hit' h hmem
      simp only [free_bit h2,Bool.cond_true] at hcode
      refine ih (put_valid hs i v he hle) ?_ hcode
      intro k hk
      change (seen ||| (1 <<< i.val)).testBit k.val = true
      rcases List.mem_cons.mp hk with rfl | hk
      · simp
      · simp [hv k hk]

theorem init_valid (ps : Limits) (hf : Fixed x ps)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630) :
    Valid (reflect x) (ps.map Prod.fst) (init ps) := by
  induction ps with
  | nil => exact empty_valid _
  | cons pair ps ih =>
    obtain ⟨i,v⟩ := pair
    have hs := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    have he : x i = v := hf _ (List.mem_cons_self ..)
    exact put_valid hs i (630-v).toNat (by unfold reflect; have := hh i; omega)
      (by have := hl i; omega)

theorem impossible {b : Search.Box} {ps : Limits} {code : Nat}
    (hx : Proper x) (hb : Search.Within x b)
    (hl : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 630)
    (hf : Fixed x ps) (hc : guided b ps code = 1) : False := by
  have hs := init_valid ps hf hl hh
  have hv := (seed_valid ps hf hl hh).2
  exact visit_sound' hx hb hl hh hs hv (fuel := 23) (g := code) (by
    change guided b ps code ≠ 0
    rw [hc]; decide)

theorem leaf {b : Search.Box} {ps : Limits} (g : Nat)
    (h : guided b ps g = 1) : Split.Closed b ps := by
  intro x hx hb hl hh hf
  exact impossible hx hb hl hh hf h

end LeapsInBounds.Proofs.GolombThirty.FastBoard
