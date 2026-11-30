import CardinalityNineOuterRepair105Data
import CardinalityNineOuterRepair105C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes105 : NineOuterRoutes := [
  (191,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (439,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (445,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (446,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(0,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (487,[
    (512,(0,[0, 1, 2, 6, 8, 7, 3, 4, 5]))]),
  (501,[
    (512,(2,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (502,[
    (512,(3,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (505,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases105 : Array (NineOuterCase nineOuterRepairShape105) := #[nineOuterRepairCase105_0, nineOuterRepairCase105_1, nineOuterRepairCase105_2, nineOuterRepairCase105_3, nineOuterRepairCase105_4, nineOuterRepairCase105_5]

def nineOuterRepairBoard105 : NineOuterBoard where
  s := nineOuterRepairShape105
  cases := nineOuterRepairCases105
  routes := nineOuterRepairRoutes105
  checked := by decide +kernel

#print axioms nineOuterRepairBoard105
end UnionClosedBoundary.FiniteMask
