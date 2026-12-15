module
public import LeapsInBounds.Proofs.GolombThirty.Projection
public section
namespace LeapsInBounds.Proofs.GolombThirty.Partition
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def q0 : List (Nat × Nat) := [(7,Box0.m0),(66,Box0.m13),(20,Box0.m51),(5,Box0.m52),(33,Box0.m53),(42,Box0.m55)]
private def c0 : Limits := [(0,-1191),(1,-845),(2,-499),(3,-206),(7,103),(22,-103),(26,206),(27,499),(28,845),(29,1191)]
private theorem col0 : ∀ i, lhs (unpack q0) i = coeff c0 i := by decide +kernel
private theorem rhs0 : rhs (unpack q0) = 1675831 := by decide +kernel
theorem cut0 {x : Fin 30 → Int} (hx : Proper x) :
    1675831 ≤ (-1191) * x 0 + ((-845) * x 1 + ((-499) * x 2 + ((-206) * x 3 + ((103) * x 7 + ((-103) * x 22 + ((206) * x 26 + ((499) * x 27 + ((845) * x 28 + ((1191) * x 29 + (0)))))))))) :=
  sparse_rank hx q0 c0 1675831 rhs0 col0

private def q1 : List (Nat × Nat) := [(91,Box0.m0),(116,Box0.m4),(87,Box0.m12),(87,Box0.m23),(29,Box0.m47),(48,Box0.m54),(179,Box0.m55),(29,Box0.m64),(390,Box0.m65),(29,Box0.m134),(103,Box0.m198),(29,Box0.m252),(45,Box0.m301),(8,Box0.m302)]
private def c1 : Limits := [(0,-8365),(1,-5825),(2,-3285),(3,-1222),(7,-942),(22,-471),(26,1465),(27,3675),(28,6215),(29,8755)]
private theorem col1 : ∀ i, lhs (unpack q1) i = coeff c1 i := by decide +kernel
private theorem rhs1 : rhs (unpack q1) = 12209851 := by decide +kernel
theorem cut1 {x : Fin 30 → Int} (hx : Proper x) :
    12209851 ≤ (-8365) * x 0 + ((-5825) * x 1 + ((-3285) * x 2 + ((-1222) * x 3 + ((-942) * x 7 + ((-471) * x 22 + ((1465) * x 26 + ((3675) * x 27 + ((6215) * x 28 + ((8755) * x 29 + (0)))))))))) :=
  sparse_rank hx q1 c1 12209851 rhs1 col1

private def q2 : List (Nat × Nat) := [(27,Box0.m0),(45,Box0.m37),(26,Box0.m55),(17,Box0.m56),(34,Box0.m68),(57,Box0.m69),(17,Box0.m70),(5,Box0.m273),(40,Box0.m282),(64,Box0.m299)]
private def c2 : Limits := [(0,-2319),(1,-1655),(2,-996),(3,-332),(7,-96),(22,288),(26,332),(27,932),(28,1591),(29,2255)]
private theorem col2 : ∀ i, lhs (unpack q2) i = coeff c2 i := by decide +kernel
private theorem rhs2 : rhs (unpack q2) = 3323194 := by decide +kernel
theorem cut2 {x : Fin 30 → Int} (hx : Proper x) :
    3323194 ≤ (-2319) * x 0 + ((-1655) * x 1 + ((-996) * x 2 + ((-332) * x 3 + ((-96) * x 7 + ((288) * x 22 + ((332) * x 26 + ((932) * x 27 + ((1591) * x 28 + ((2255) * x 29 + (0)))))))))) :=
  sparse_rank hx q2 c2 3323194 rhs2 col2

private def q3 : List (Nat × Nat) := [(11,Box0.m0),(21,Box0.m2),(34,Box0.m53),(15,Box0.m54),(36,Box0.m55),(5,Box0.m95),(32,Box0.m299)]
private def c3 : Limits := [(0,-1063),(1,-755),(2,-447),(3,-173),(7,69),(22,69),(26,173),(27,415),(28,702),(29,1010)]
private theorem col3 : ∀ i, lhs (unpack q3) i = coeff c3 i := by decide +kernel
private theorem rhs3 : rhs (unpack q3) = 1480229 := by decide +kernel
theorem cut3 {x : Fin 30 → Int} (hx : Proper x) :
    1480229 ≤ (-1063) * x 0 + ((-755) * x 1 + ((-447) * x 2 + ((-173) * x 3 + ((69) * x 7 + ((69) * x 22 + ((173) * x 26 + ((415) * x 27 + ((702) * x 28 + ((1010) * x 29 + (0)))))))))) :=
  sparse_rank hx q3 c3 1480229 rhs3 col3

end LeapsInBounds.Proofs.GolombThirty.Partition
