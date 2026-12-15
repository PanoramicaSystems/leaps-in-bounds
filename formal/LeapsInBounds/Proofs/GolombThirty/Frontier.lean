module
public import LeapsInBounds.Proofs.GolombThirty.Dual0
public import LeapsInBounds.Proofs.GolombThirty.Dual1
public import LeapsInBounds.Proofs.GolombThirty.Dual2
public import LeapsInBounds.Proofs.GolombThirty.Dual3
public import LeapsInBounds.Proofs.GolombThirty.Sum141
public import LeapsInBounds.Proofs.GolombThirty.Search
@[expose] public section
namespace LeapsInBounds.Proofs.GolombThirty.Partition
set_option maxRecDepth 65536
set_option maxHeartbeats 0
/-- Pairs of eighth marks still requiring separate searches, zero-based indices 7 and 22. -/
def cells : List (Int × Int) :=
  [(126,491),(126,492),(127,490),(127,491),(127,493),(127,494),(128,489),(128,490),(128,492),(128,493),(128,494),(129,488),(129,489),(129,491),(129,492),(129,493),(130,488),(130,490),(130,491),(130,492),(130,496),(131,489),(131,490),(131,491),(131,495),(132,488),(132,489),(132,490),(132,494),(133,488),(133,489),(133,493),(134,488),(134,492),(135,491),(135,500),(135,501),(135,502),(136,490),(136,499),(136,500),(136,501),(137,498),(137,499),(137,500),(137,502),(138,497),(138,498),(138,499),(138,501),(138,503),(139,496),(139,497),(139,498),(139,500),(139,502),(140,495),(140,496),(140,497),(140,499)]

abbrev allowed (a b : Int) : Prop :=
  (-37825) ≤ (103)*a + (-103)*b ∧
  (-368134) ≤ (-942)*a + (-471)*b ∧
  (127539) ≤ (-96)*a + (288)*b ∧
  (42406) ≤ (69)*a + (69)*b ∧
  (-38938) ≤ (-666)*a + (111)*b ∧
  (79027) ≤ (-224)*a + (224)*b ∧
  (112934) ≤ (37)*a + (222)*b ∧
  a+b ≠ 615 ∧
  a+b ≠ 616 ∧
  a+b ≠ 619 ∧
  a+b ≠ 623 ∧
  a+b ≠ 624 ∧
  a+b ≠ 625 ∧
  a+b ≠ 627 ∧
  a+b ≠ 628 ∧
  a+b ≠ 629 ∧
  a+b ≠ 630 ∧
  a+b ≠ 631 ∧
  a+b ≠ 632 ∧
  a+b ≠ 633 ∧
  a+b ≠ 634 ∧
  a+b ≠ 638 ∧
  a+b ≠ 640 ∧
  (a = 131 → b ≠ 487) ∧
  (a = 134 → b ≠ 501) ∧
  (a = 136 → b ≠ 503) ∧
  (a = 139 → b ≠ 503) ∧
  (a = 140 → b ≠ 501) ∧
  a ≠ 141

instance (a b : Int) : Decidable (allowed a b) := by unfold allowed; infer_instance

private theorem checked : (Search.values 126 141).all (fun a =>
    (Search.values 487 503).all (fun b => decide (allowed a b → (a,b) ∈ cells))) = true := by
  decide +kernel

private theorem collision_free {x : Fin 30 → Int} (hx : Proper x)
    {i j k l : Fin 30} {a b : Int} (hi : x i = a) (hj : x j = b)
    (h : i < k ∧ l < j ∧ i ≠ l) : x k + x l ≠ a + b := by
  intro eq
  exact h.2.2 (hx.unique i k l j h.1 h.2.1 (by omega)).1

theorem cover {x : Fin 30 → Int} (hx : Proper x)
    (h0 : x 0 = 0)
    (h1 : x 1 = 1)
    (h2 : x 2 = 4)
    (h3 : x 3 = 10)
    (h29 : x 29 = 630)
    (h28 : x 28 = 628)
    (h27 : x 27 = 623)
    (h26 : x 26 = 615)
    (ha : 126 ≤ x 7 ∧ x 7 ≤ 141) (hb : 487 ≤ x 22 ∧ x 22 ≤ 503) :
    (x 7, x 22) ∈ cells := by
  have ma : x 7 ∈ Search.values 126 141 := by
    refine List.mem_map.mpr ⟨(x 7 - 126).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  have mb : x 22 ∈ Search.values 487 503 := by
    refine List.mem_map.mpr ⟨(x 22 - 487).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked _ ma) _ mb)
  unfold allowed
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · have h := cut0 hx
    omega
  · have h := cut1 hx
    omega
  · have h := cut2 hx
    omega
  · have h := cut3 hx
    omega
  · have h := cut4 hx
    omega
  · have h := cut5 hx
    omega
  · have h := cut6 hx
    omega
  · exact collision_free hx h0 h26 (by decide)
  · exact collision_free hx h1 h26 (by decide)
  · exact collision_free hx h2 h26 (by decide)
  · exact collision_free hx h0 h27 (by decide)
  · exact collision_free hx h1 h27 (by decide)
  · exact collision_free hx h3 h26 (by decide)
  · exact collision_free hx h2 h27 (by decide)
  · exact collision_free hx h0 h28 (by decide)
  · exact collision_free hx h1 h28 (by decide)
  · exact collision_free hx h0 h29 (by decide)
  · exact collision_free hx h1 h29 (by decide)
  · exact collision_free hx h2 h28 (by decide)
  · exact collision_free hx h3 h27 (by decide)
  · exact collision_free hx h2 h29 (by decide)
  · exact collision_free hx h3 h28 (by decide)
  · exact collision_free hx h3 h29 (by decide)
  · intro e7 e22
    have lo := cut7 hx
    have hi := cut8 hx
    omega
  · intro e7 e22
    have lo := cut9 hx
    have hi := cut10 hx
    exact (by decide : (5 : Fin 30) ≠ 7) (hx.unique 5 24 7 26 (by decide) (by decide) (by omega)).1
  · intro e7 e22
    have lo := cut11 hx
    have hi := cut12 hx
    omega
  · intro e7 e22
    have lo := cut13 hx
    have hi := cut14 hx
    omega
  · intro e7 e22
    have lo := cut15 hx
    have hi := cut16 hx
    have f628 := collision_free (k:=10) (l:=19) hx h0 h28 (by decide)
    have f629 := collision_free (k:=10) (l:=19) hx h1 h28 (by decide)
    have f630 := collision_free (k:=10) (l:=19) hx h0 h29 (by decide)
    have f631 := collision_free (k:=10) (l:=19) hx h1 h29 (by decide)
    have f632 := collision_free (k:=10) (l:=19) hx h2 h28 (by decide)
    have f633 := collision_free (k:=10) (l:=19) hx h3 h27 (by decide)
    have f634 := collision_free (k:=10) (l:=19) hx h2 h29 (by decide)
    omega
  · intro e7
    exact Sum141.impossible hx h0 h1 h2 h3 e7 h26 h27 h28 h29

end LeapsInBounds.Proofs.GolombThirty.Partition
