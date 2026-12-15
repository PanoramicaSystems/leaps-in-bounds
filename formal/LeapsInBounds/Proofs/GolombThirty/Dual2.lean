module
public import LeapsInBounds.Proofs.GolombThirty.Projection
public section
namespace LeapsInBounds.Proofs.GolombThirty.Partition
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def q7 : List (Nat × Nat) := [(21,Box0.m0),(15,Box0.m14),(35,Box0.m37),(22,Box0.m55),(15,Box0.m68),(10,Box0.m69),(10,Box0.m282)]
private def c7 : Limits := [(0,-896),(1,-640),(2,-384),(3,-128),(7,-73),(8,44),(21,-44),(22,73),(26,128),(27,384),(28,640),(29,896)]
private theorem col7 : ∀ i, lhs (unpack q7) i = coeff c7 i := by decide +kernel
private theorem rhs7 : rhs (unpack q7) = 1292960 := by decide +kernel
theorem cut7 {x : Fin 30 → Int} (hx : Proper x) :
    1292960 ≤ (-896) * x 0 + ((-640) * x 1 + ((-384) * x 2 + ((-128) * x 3 + ((-73) * x 7 + ((44) * x 8 + ((-44) * x 21 + ((73) * x 22 + ((128) * x 26 + ((384) * x 27 + ((640) * x 28 + ((896) * x 29 + (0)))))))))))) :=
  sparse_rank hx q7 c7 1292960 rhs7 col7

private def q8 : List (Nat × Nat) := [(1,Box0.m14),(1,Box0.m55),(1,Box0.m68),(3,Box0.m69),(3,Box0.m282),(7,Box0.m299)]
private def c8 : Limits := [(0,-112),(1,-80),(2,-48),(3,-16),(7,4),(8,-5),(21,5),(22,17),(26,16),(27,41),(28,73),(29,105)]
private theorem col8 : ∀ i, lhs (unpack q8) i = coeff c8 i := by decide +kernel
private theorem rhs8 : rhs (unpack q8) = 157329 := by decide +kernel
theorem cut8 {x : Fin 30 → Int} (hx : Proper x) :
    157329 ≤ (-112) * x 0 + ((-80) * x 1 + ((-48) * x 2 + ((-16) * x 3 + ((4) * x 7 + ((-5) * x 8 + ((5) * x 21 + ((17) * x 22 + ((16) * x 26 + ((41) * x 27 + ((73) * x 28 + ((105) * x 29 + (0)))))))))))) :=
  sparse_rank hx q8 c8 157329 rhs8 col8

private def q9 : List (Nat × Nat) := [(2,Box0.m0),(16,Box0.m13),(5,Box0.m51),(8,Box0.m53),(12,Box0.m55)]
private def c9 : Limits := [(0,-296),(1,-210),(2,-124),(3,-51),(5,5),(7,23),(22,-23),(24,-5),(26,51),(27,124),(28,210),(29,296)]
private theorem col9 : ∀ i, lhs (unpack q9) i = coeff c9 i := by decide +kernel
private theorem rhs9 : rhs (unpack q9) = 414911 := by decide +kernel
theorem cut9 {x : Fin 30 → Int} (hx : Proper x) :
    414911 ≤ (-296) * x 0 + ((-210) * x 1 + ((-124) * x 2 + ((-51) * x 3 + ((5) * x 5 + ((23) * x 7 + ((-23) * x 22 + ((-5) * x 24 + ((51) * x 26 + ((124) * x 27 + ((210) * x 28 + ((296) * x 29 + (0)))))))))))) :=
  sparse_rank hx q9 c9 414911 rhs9 col9

private def q10 : List (Nat × Nat) := [(4,Box0.m13),(1,Box0.m51),(2,Box0.m52),(2,Box0.m53)]
private def c10 : Limits := [(0,-62),(1,-44),(2,-26),(3,-11),(5,-7),(7,9),(22,-9),(24,7),(26,11),(27,26),(28,44),(29,62)]
private theorem col10 : ∀ i, lhs (unpack q10) i = coeff c10 i := by decide +kernel
private theorem rhs10 : rhs (unpack q10) = 89457 := by decide +kernel
theorem cut10 {x : Fin 30 → Int} (hx : Proper x) :
    89457 ≤ (-62) * x 0 + ((-44) * x 1 + ((-26) * x 2 + ((-11) * x 3 + ((-7) * x 5 + ((9) * x 7 + ((-9) * x 22 + ((7) * x 24 + ((11) * x 26 + ((26) * x 27 + ((44) * x 28 + ((62) * x 29 + (0)))))))))))) :=
  sparse_rank hx q10 c10 89457 rhs10 col10

private def q11 : List (Nat × Nat) := [(18,Box0.m13),(7,Box0.m51),(10,Box0.m55),(9,Box0.m198),(9,Box0.m301),(5,Box0.m302)]
private def c11 : Limits := [(0,-379),(1,-263),(2,-147),(3,-38),(4,20),(7,10),(22,-33),(25,-20),(26,61),(27,147),(28,263),(29,379)]
private theorem col11 : ∀ i, lhs (unpack q11) i = coeff c11 i := by decide +kernel
private theorem rhs11 : rhs (unpack q11) = 505284 := by decide +kernel
theorem cut11 {x : Fin 30 → Int} (hx : Proper x) :
    505284 ≤ (-379) * x 0 + ((-263) * x 1 + ((-147) * x 2 + ((-38) * x 3 + ((20) * x 4 + ((10) * x 7 + ((-33) * x 22 + ((-20) * x 25 + ((61) * x 26 + ((147) * x 27 + ((263) * x 28 + ((379) * x 29 + (0)))))))))))) :=
  sparse_rank hx q11 c11 505284 rhs11 col11

private def q12 : List (Nat × Nat) := [(18,Box0.m13),(5,Box0.m51),(9,Box0.m53),(11,Box0.m55),(1,Box0.m302)]
private def c12 : Limits := [(0,-308),(1,-220),(2,-132),(3,-58),(4,-5),(7,29),(22,-30),(25,5),(26,59),(27,132),(28,220),(29,308)]
private theorem col12 : ∀ i, lhs (unpack q12) i = coeff c12 i := by decide +kernel
private theorem rhs12 : rhs (unpack q12) = 441066 := by decide +kernel
theorem cut12 {x : Fin 30 → Int} (hx : Proper x) :
    441066 ≤ (-308) * x 0 + ((-220) * x 1 + ((-132) * x 2 + ((-58) * x 3 + ((-5) * x 4 + ((29) * x 7 + ((-30) * x 22 + ((5) * x 25 + ((59) * x 26 + ((132) * x 27 + ((220) * x 28 + ((308) * x 29 + (0)))))))))))) :=
  sparse_rank hx q12 c12 441066 rhs12 col12

end LeapsInBounds.Proofs.GolombThirty.Partition
