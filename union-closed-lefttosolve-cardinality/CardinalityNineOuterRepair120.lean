import CardinalityNineOuterRepair120Data
import CardinalityNineOuterRepair120C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes120 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (475,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(3,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (478,[
    (512,(3,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 5, 6, 3, 4, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 2, 5, 6, 3, 4, 7, 8]))]),
  (501,[
    (512,(3,[0, 2, 1, 5, 6, 3, 4, 7, 8]))]),
  (502,[
    (512,(3,[2, 0, 1, 5, 6, 3, 4, 7, 8]))]),
  (505,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(4,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(4,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases120 : Array (NineOuterCase nineOuterRepairShape120) := #[nineOuterRepairCase120_0, nineOuterRepairCase120_1, nineOuterRepairCase120_2, nineOuterRepairCase120_3, nineOuterRepairCase120_4]

def nineOuterRepairBoard120 : NineOuterBoard where
  s := nineOuterRepairShape120
  cases := nineOuterRepairCases120
  routes := nineOuterRepairRoutes120
  checked := by decide +kernel

#print axioms nineOuterRepairBoard120
end UnionClosedBoundary.FiniteMask
