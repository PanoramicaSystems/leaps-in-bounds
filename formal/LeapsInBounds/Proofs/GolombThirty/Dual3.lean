module
public import LeapsInBounds.Proofs.GolombThirty.Projection
public section
namespace LeapsInBounds.Proofs.GolombThirty.Partition
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def q13 : List (Nat × Nat) := [(2,Box0.m21),(3,Box0.m51),(1,Box0.m198),(1,Box0.m301),(5,Box0.m302)]
private def c13 : Limits := [(0,-79),(1,-55),(2,-33),(3,-12),(6,10),(7,-4),(22,-7),(23,-10),(26,19),(27,33),(28,57),(29,81)]
private theorem col13 : ∀ i, lhs (unpack q13) i = coeff c13 i := by decide +kernel
private theorem rhs13 : rhs (unpack q13) = 110500 := by decide +kernel
theorem cut13 {x : Fin 30 → Int} (hx : Proper x) :
    110500 ≤ (-79) * x 0 + ((-55) * x 1 + ((-33) * x 2 + ((-12) * x 3 + ((10) * x 6 + ((-4) * x 7 + ((-7) * x 22 + ((-10) * x 23 + ((19) * x 26 + ((33) * x 27 + ((57) * x 28 + ((81) * x 29 + (0)))))))))))) :=
  sparse_rank hx q13 c13 110500 rhs13 col13

private def q14 : List (Nat × Nat) := [(30,Box0.m4),(24,Box0.m12),(114,Box0.m21),(24,Box0.m23),(4,Box0.m53),(57,Box0.m55),(6,Box0.m72),(6,Box0.m134),(26,Box0.m198),(8,Box0.m301),(6,Box0.m309)]
private def c14 : Limits := [(0,-1997),(1,-1387),(2,-891),(3,-315),(6,-59),(7,-115),(22,-159),(23,59),(26,361),(27,891),(28,1501),(29,2111)]
private theorem col14 : ∀ i, lhs (unpack q14) i = coeff c14 i := by decide +kernel
private theorem rhs14 : rhs (unpack q14) = 2970275 := by decide +kernel
theorem cut14 {x : Fin 30 → Int} (hx : Proper x) :
    2970275 ≤ (-1997) * x 0 + ((-1387) * x 1 + ((-891) * x 2 + ((-315) * x 3 + ((-59) * x 6 + ((-115) * x 7 + ((-159) * x 22 + ((59) * x 23 + ((361) * x 26 + ((891) * x 27 + ((1501) * x 28 + ((2111) * x 29 + (0)))))))))))) :=
  sparse_rank hx q14 c14 2970275 rhs14 col14

private def q15 : List (Nat × Nat) := [(88,Box0.m0),(178,Box0.m4),(120,Box0.m12),(120,Box0.m23),(81,Box0.m55),(29,Box0.m64),(337,Box0.m65),(29,Box0.m66),(29,Box0.m72),(29,Box0.m86),(36,Box0.m198),(40,Box0.m301)]
private def c15 : Limits := [(0,-7355),(1,-5123),(2,-2891),(3,-1145),(7,-909),(10,91),(19,91),(22,-389),(26,1250),(27,3228),(28,5460),(29,7692)]
private theorem col15 : ∀ i, lhs (unpack q15) i = coeff c15 i := by decide +kernel
private theorem rhs15 : rhs (unpack q15) = 10761448 := by decide +kernel
theorem cut15 {x : Fin 30 → Int} (hx : Proper x) :
    10761448 ≤ (-7355) * x 0 + ((-5123) * x 1 + ((-2891) * x 2 + ((-1145) * x 3 + ((-909) * x 7 + ((91) * x 10 + ((91) * x 19 + ((-389) * x 22 + ((1250) * x 26 + ((3228) * x 27 + ((5460) * x 28 + ((7692) * x 29 + (0)))))))))))) :=
  sparse_rank hx q15 c15 10761448 rhs15 col15

private def q16 : List (Nat × Nat) := [(139,Box0.m0),(29,Box0.m4),(29,Box0.m47),(150,Box0.m54),(302,Box0.m55),(443,Box0.m65),(29,Box0.m134),(224,Box0.m198),(50,Box0.m301),(29,Box0.m309)]
private def c16 : Limits := [(0,-9375),(1,-6527),(2,-3679),(3,-1274),(7,-921),(10,-116),(19,-116),(22,-537),(26,1635),(27,4122),(28,6970),(29,9818)]
private theorem col16 : ∀ i, lhs (unpack q16) i = coeff c16 i := by decide +kernel
private theorem rhs16 : rhs (unpack q16) = 13630418 := by decide +kernel
theorem cut16 {x : Fin 30 → Int} (hx : Proper x) :
    13630418 ≤ (-9375) * x 0 + ((-6527) * x 1 + ((-3679) * x 2 + ((-1274) * x 3 + ((-921) * x 7 + ((-116) * x 10 + ((-116) * x 19 + ((-537) * x 22 + ((1635) * x 26 + ((4122) * x 27 + ((6970) * x 28 + ((9818) * x 29 + (0)))))))))))) :=
  sparse_rank hx q16 c16 13630418 rhs16 col16

end LeapsInBounds.Proofs.GolombThirty.Partition
