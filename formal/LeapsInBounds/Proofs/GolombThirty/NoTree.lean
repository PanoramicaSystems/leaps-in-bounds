module
public import LeapsInBounds.Proofs.GolombThirty.Search

/-! Exhaust a finite coordinate box without supplying an explicit search tree. -/
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.NoTree

abbrev Position := Fin 30 × Int

structure Edge where
  first : Fin 30
  last : Fin 30
  span : Int

def segment (p q : Position) : Edge :=
  if p.1 < q.1 then ⟨p.1, q.1, q.2 - p.2⟩ else ⟨q.1, p.1, p.2-q.2⟩

def Represents (x : Fin 30 → Int) (e : Edge) : Prop := e.span = x e.last - x e.first

private theorem segment_rep {x : Fin 30 → Int} {p q : Position}
    (hp : p.2 = x p.1) (hq : q.2 = x q.1) : Represents x (segment p q) := by
  unfold segment Represents
  split <;> simp [hp,hq]

def collision (a b : Edge) : Bool :=
  a.span == b.span && decide (a.first < a.last ∧ b.first < b.last ∧
    (a.first ≠ b.first ∨ a.last ≠ b.last))

private theorem no_collision {x : Fin 30 → Int} (hx : Proper x) (a b : Edge)
    (ha : Represents x a) (hb : Represents x b) : collision a b = false := by
  cases h : collision a b with
  | false => rfl
  | true =>
    simp only [collision, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨heq, hi, hj, hne⟩ := h
    obtain ⟨h1,h2⟩ := hx.unique a.first a.last b.first b.last hi hj
      (ha.symm.trans (heq.trans hb))
    exact False.elim (hne.elim (fun h => h h1) (fun h => h h2))

def clean (left right : List Edge) : Bool :=
  left.all (fun a => right.all (fun b => !(collision a b)))

private theorem clean_real {x : Fin 30 → Int} (hx : Proper x) (l r : List Edge)
    (hl : ∀ e ∈ l, Represents x e) (hr : ∀ e ∈ r, Represents x e) : clean l r = true := by
  unfold clean
  simp only [List.all_eq_true]
  intro a ha b hb
  simp [no_collision hx a b (hl a ha) (hr b hb)]

def edges : List Position → List Edge
  | [] => []
  | p :: ps => ps.map (segment p) ++ edges ps

private theorem fresh_real {x : Fin 30 → Int} {p : Position} (hp : p.2 = x p.1)
    (ps : List Position) (hs : ∀ q ∈ ps, q.2 = x q.1) :
    ∀ e ∈ ps.map (segment p), Represents x e := by
  intro e h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact segment_rep hp (hs q hq)

private theorem edges_real {x : Fin 30 → Int} (ps : List Position)
    (hs : ∀ q ∈ ps, q.2 = x q.1) : ∀ e ∈ edges ps, Represents x e := by
  induction ps with
  | nil => simp [edges]
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, q.2 = x q.1 := fun q h => hs q (by simp [h])
    intro e he
    rcases List.mem_append.mp he with hl | hr
    · exact fresh_real (hs p (by simp)) ps ht e hl
    · exact ih ht e hr

def ordered (p q : Position) : Bool :=
  decide ((p.1 < q.1 → p.2 < q.2) ∧ (q.1 < p.1 → q.2 < p.2))

def compatible (p : Position) (ps : List Position) (es : List Edge) : Bool :=
  let fresh := ps.map (segment p)
  ps.all (ordered p) && clean fresh es && clean fresh fresh

private theorem compatible_real {x : Fin 30 → Int} (hx : Proper x)
    (p : Position) (hp : p.2 = x p.1) (ps : List Position)
    (hs : ∀ q ∈ ps, q.2 = x q.1) :
    compatible p ps (edges ps) = true := by
  simp only [compatible, Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr ?_, clean_real hx _ _ (fresh_real hp ps hs) (edges_real ps hs)⟩,
    clean_real hx _ _ (fresh_real hp ps hs) (fresh_real hp ps hs)⟩
  intro q hq
  simp only [ordered, decide_eq_true_eq]
  rw [hp, hs q hq]
  exact ⟨fun h => hx.mono h, fun h => hx.mono h⟩

def survivors (b : Search.Box) (ps : List Position) (es : List Edge) (i : Fin 30) : List Int :=
  (Search.values (b i).1 (b i).2).filter (fun v => compatible (i,v) ps es)

private theorem real_survives {x : Fin 30 → Int} (hx : Proper x) {b : Search.Box}
    (hb : Search.Within x b) (ps : List Position) (hs : ∀ q ∈ ps, q.2 = x q.1)
    (i : Fin 30) : x i ∈ survivors b ps (edges ps) i := by
  refine List.mem_filter.mpr ⟨?_, compatible_real hx (i,x i) rfl ps hs⟩
  obtain ⟨hlo,hhi⟩ := hb i
  unfold Search.values
  refine List.mem_map.mpr ⟨(x i - (b i).1).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

/-- Choose the smallest surviving domain, breaking ties by the earlier index. -/
def pick (b : Search.Box) (ps : List Position) (es : List Edge) (i : Fin 30)
    (rest : List (Fin 30)) : Fin 30 × List Int :=
  rest.foldl (fun best j =>
    let vs := survivors b ps es j
    if vs.length < best.2.length then (j,vs) else best) (i,survivors b ps es i)

private theorem pick_has {x : Fin 30 → Int} (hx : Proper x) {b : Search.Box}
    (hb : Search.Within x b) (ps : List Position) (hs : ∀ q ∈ ps, q.2 = x q.1)
    (i : Fin 30) (rest : List (Fin 30)) :
    x (pick b ps (edges ps) i rest).1 ∈ (pick b ps (edges ps) i rest).2 := by
  unfold pick
  generalize hb0 : (i,survivors b ps (edges ps) i) = best
  have hbest : x best.1 ∈ best.2 := by
    rw [← hb0]
    exact real_survives hx hb ps hs i
  clear hb0
  induction rest generalizing best with
  | nil => exact hbest
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    dsimp only
    split
    · exact real_survives hx hb ps hs j
    · exact hbest

/-- True certifies exhaustion. A lack of fuel or a full assignment yields false. -/
def exhaust : Nat → Search.Box → List Position → List (Fin 30) → Bool
  | 0, _, _, _ => false
  | _+1, _, _, [] => false
  | fuel+1, b, ps, i::rest =>
    let best := pick b ps (edges ps) i rest
    best.2.all (fun v => exhaust fuel b ((best.1,v)::ps) ((i::rest).erase best.1))

theorem impossible {x : Fin 30 → Int} (hx : Proper x) {b : Search.Box}
    (hb : Search.Within x b) (ps : List Position) (hs : ∀ q ∈ ps, q.2 = x q.1)
    (pending : List (Fin 30)) (fuel : Nat) (h : exhaust fuel b ps pending = true) : False := by
  induction fuel generalizing ps pending with
  | zero => simp [exhaust] at h
  | succ n ih =>
    cases pending with
    | nil => simp [exhaust] at h
    | cons i rest =>
      have hp := pick_has hx hb ps hs i rest
      simp only [exhaust, List.all_eq_true] at h
      apply ih _ _ _ (h _ hp)
      intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · rw [hq]
      · exact hs q hq

end LeapsInBounds.Proofs.GolombThirty.NoTree
