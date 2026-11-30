import CardinalityNineOuterRepair6Data
import CardinalityNineOuterRepair6C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes6 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases6 : Array (NineOuterCase nineOuterRepairShape6) := #[nineOuterRepairCase6_0, nineOuterRepairCase6_1, nineOuterRepairCase6_2, nineOuterRepairCase6_3]

def nineOuterRepairBoard6 : NineOuterBoard where
  s := nineOuterRepairShape6
  cases := nineOuterRepairCases6
  routes := nineOuterRepairRoutes6
  checked := by decide +kernel

#print axioms nineOuterRepairBoard6
end UnionClosedBoundary.FiniteMask
