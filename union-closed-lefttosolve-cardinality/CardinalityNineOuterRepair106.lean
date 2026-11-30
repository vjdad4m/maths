import CardinalityNineOuterRepair106Data
import CardinalityNineOuterRepair106C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes106 : NineOuterRoutes := [
  (191,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (443,[
    (512,(1,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (446,[
    (512,(1,[4, 5, 0, 1, 2, 3, 6, 7, 8]))]),
  (463,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(3,[2, 3, 0, 1, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(3,[2, 3, 4, 5, 0, 1, 6, 7, 8]))]),
  (508,[
    (512,(2,[4, 5, 0, 1, 2, 3, 6, 7, 8]))])]
private def nineOuterRepairCases106 : Array (NineOuterCase nineOuterRepairShape106) := #[nineOuterRepairCase106_0, nineOuterRepairCase106_1, nineOuterRepairCase106_2, nineOuterRepairCase106_3]

def nineOuterRepairBoard106 : NineOuterBoard where
  s := nineOuterRepairShape106
  cases := nineOuterRepairCases106
  routes := nineOuterRepairRoutes106
  checked := by decide +kernel

#print axioms nineOuterRepairBoard106
end UnionClosedBoundary.FiniteMask
