import CardinalityNineOuterRepair107Data
import CardinalityNineOuterRepair107C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes107 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases107 : Array (NineOuterCase nineOuterRepairShape107) := #[nineOuterRepairCase107_0, nineOuterRepairCase107_1, nineOuterRepairCase107_2, nineOuterRepairCase107_3]

def nineOuterRepairBoard107 : NineOuterBoard where
  s := nineOuterRepairShape107
  cases := nineOuterRepairCases107
  routes := nineOuterRepairRoutes107
  checked := by decide +kernel

#print axioms nineOuterRepairBoard107
end UnionClosedBoundary.FiniteMask
