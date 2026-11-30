import CardinalityNineOuterRepair102Data
import CardinalityNineOuterRepair102C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes102 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 4, 5, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases102 : Array (NineOuterCase nineOuterRepairShape102) := #[nineOuterRepairCase102_0, nineOuterRepairCase102_1, nineOuterRepairCase102_2, nineOuterRepairCase102_3, nineOuterRepairCase102_4]

def nineOuterRepairBoard102 : NineOuterBoard where
  s := nineOuterRepairShape102
  cases := nineOuterRepairCases102
  routes := nineOuterRepairRoutes102
  checked := by decide +kernel

#print axioms nineOuterRepairBoard102
end UnionClosedBoundary.FiniteMask
