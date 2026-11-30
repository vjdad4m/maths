import CardinalityNineOuterRepair132Data
import CardinalityNineOuterRepair132C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes132 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(2,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (475,[
    (512,(2,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (477,[
    (512,(2,[0, 4, 1, 2, 3, 5, 6, 7, 8]))]),
  (478,[
    (512,(2,[4, 0, 1, 2, 3, 5, 6, 7, 8]))]),
  (487,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(3,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(3,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(3,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 3, 4, 2, 5, 6, 7, 8]))]),
  (501,[
    (512,(3,[0, 3, 1, 4, 2, 5, 6, 7, 8]))]),
  (502,[
    (512,(3,[3, 0, 1, 4, 2, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[3, 0, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[3, 4, 0, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases132 : Array (NineOuterCase nineOuterRepairShape132) := #[nineOuterRepairCase132_0, nineOuterRepairCase132_1, nineOuterRepairCase132_2, nineOuterRepairCase132_3]

def nineOuterRepairBoard132 : NineOuterBoard where
  s := nineOuterRepairShape132
  cases := nineOuterRepairCases132
  routes := nineOuterRepairRoutes132
  checked := by decide +kernel

#print axioms nineOuterRepairBoard132
end UnionClosedBoundary.FiniteMask
