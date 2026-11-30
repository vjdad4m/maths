import CardinalityNineOuterRepair3Data
import CardinalityNineOuterRepair3C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes3 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(0,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases3 : Array (NineOuterCase nineOuterRepairShape3) := #[nineOuterRepairCase3_0, nineOuterRepairCase3_1, nineOuterRepairCase3_2]

def nineOuterRepairBoard3 : NineOuterBoard where
  s := nineOuterRepairShape3
  cases := nineOuterRepairCases3
  routes := nineOuterRepairRoutes3
  checked := by decide +kernel

#print axioms nineOuterRepairBoard3
end UnionClosedBoundary.FiniteMask
