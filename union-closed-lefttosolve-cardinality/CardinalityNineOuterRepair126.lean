import CardinalityNineOuterRepair126Data
import CardinalityNineOuterRepair126C0
import CardinalityNineOuterRepair126C1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes126 : NineOuterRoutes := [
  (191,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (443,[
    (512,(1,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (445,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (446,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(5,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (505,[
    (512,(5,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(5,[1, 0, 4, 5, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(6,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases126 : Array (NineOuterCase nineOuterRepairShape126) := #[nineOuterRepairCase126_0, nineOuterRepairCase126_1, nineOuterRepairCase126_2, nineOuterRepairCase126_3, nineOuterRepairCase126_4, nineOuterRepairCase126_5, nineOuterRepairCase126_6]

def nineOuterRepairBoard126 : NineOuterBoard where
  s := nineOuterRepairShape126
  cases := nineOuterRepairCases126
  routes := nineOuterRepairRoutes126
  checked := by decide +kernel

#print axioms nineOuterRepairBoard126
end UnionClosedBoundary.FiniteMask
