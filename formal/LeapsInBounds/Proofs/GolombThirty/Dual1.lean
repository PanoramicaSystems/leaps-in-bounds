module
public import LeapsInBounds.Proofs.GolombThirty.Projection
public section
namespace LeapsInBounds.Proofs.GolombThirty.Partition
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def q4 : List (Nat × Nat) := [(57,Box0.m0),(66,Box0.m4),(95,Box0.m37),(59,Box0.m47),(19,Box0.m55),(7,Box0.m60),(163,Box0.m65),(66,Box0.m68),(96,Box0.m69),(59,Box0.m70),(37,Box0.m282)]
private def c4 : Limits := [(0,-4905),(1,-3457),(2,-2009),(3,-724),(7,-666),(22,111),(26,790),(27,2172),(28,3620),(29,5068)]
private theorem col4 : ∀ i, lhs (unpack q4) i = coeff c4 i := by decide +kernel
private theorem rhs4 : rhs (unpack q4) = 7247535 := by decide +kernel
theorem cut4 {x : Fin 30 → Int} (hx : Proper x) :
    7247535 ≤ (-4905) * x 0 + ((-3457) * x 1 + ((-2009) * x 2 + ((-724) * x 3 + ((-666) * x 7 + ((111) * x 22 + ((790) * x 26 + ((2172) * x 27 + ((3620) * x 28 + ((5068) * x 29 + (0)))))))))) :=
  sparse_rank hx q4 c4 7247535 rhs4 col4

private def q5 : List (Nat × Nat) := [(27,Box0.m0),(45,Box0.m37),(26,Box0.m55),(17,Box0.m56),(34,Box0.m68),(57,Box0.m69),(17,Box0.m70),(69,Box0.m273),(40,Box0.m282)]
private def c5 : Limits := [(0,-2255),(1,-1591),(2,-996),(3,-332),(7,-224),(22,224),(26,332),(27,996),(28,1591),(29,2255)]
private theorem col5 : ∀ i, lhs (unpack q5) i = coeff c5 i := by decide +kernel
private theorem rhs5 : rhs (unpack q5) = 3314618 := by decide +kernel
theorem cut5 {x : Fin 30 → Int} (hx : Proper x) :
    3314618 ≤ (-2255) * x 0 + ((-1591) * x 1 + ((-996) * x 2 + ((-332) * x 3 + ((-224) * x 7 + ((224) * x 22 + ((332) * x 26 + ((996) * x 27 + ((1591) * x 28 + ((2255) * x 29 + (0)))))))))) :=
  sparse_rank hx q5 c5 3314618 rhs5 col5

private def q6 : List (Nat × Nat) := [(18,Box0.m0),(10,Box0.m14),(30,Box0.m37),(16,Box0.m55),(3,Box0.m68),(52,Box0.m69),(45,Box0.m72),(7,Box0.m125),(7,Box0.m154),(84,Box0.m299)]
private def c6 : Limits := [(0,-1904),(1,-1360),(2,-816),(3,-324),(7,37),(22,222),(26,317),(27,732),(28,1276),(29,1820)]
private theorem col6 : ∀ i, lhs (unpack q6) i = coeff c6 i := by decide +kernel
private theorem rhs6 : rhs (unpack q6) = 2703989 := by decide +kernel
theorem cut6 {x : Fin 30 → Int} (hx : Proper x) :
    2703989 ≤ (-1904) * x 0 + ((-1360) * x 1 + ((-816) * x 2 + ((-324) * x 3 + ((37) * x 7 + ((222) * x 22 + ((317) * x 26 + ((732) * x 27 + ((1276) * x 28 + ((1820) * x 29 + (0)))))))))) :=
  sparse_rank hx q6 c6 2703989 rhs6 col6

end LeapsInBounds.Proofs.GolombThirty.Partition
