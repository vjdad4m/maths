import CardinalityNineOuterRepair61Data
import CardinalityNineOuterRepair61C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes61 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases61 : Array (NineOuterCase nineOuterRepairShape61) := #[nineOuterRepairCase61_0, nineOuterRepairCase61_1, nineOuterRepairCase61_2, nineOuterRepairCase61_3, nineOuterRepairCase61_4]

def nineOuterRepairBoard61 : NineOuterBoard where
  s := nineOuterRepairShape61
  cases := nineOuterRepairCases61
  routes := nineOuterRepairRoutes61
  checked := by decide +kernel

#print axioms nineOuterRepairBoard61
end UnionClosedBoundary.FiniteMask
