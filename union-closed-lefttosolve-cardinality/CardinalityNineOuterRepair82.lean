import CardinalityNineOuterRepair82Data
import CardinalityNineOuterRepair82C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes82 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (439,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 6, 4, 5, 7, 8]))]),
  (501,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases82 : Array (NineOuterCase nineOuterRepairShape82) := #[nineOuterRepairCase82_0, nineOuterRepairCase82_1, nineOuterRepairCase82_2, nineOuterRepairCase82_3, nineOuterRepairCase82_4, nineOuterRepairCase82_5]

def nineOuterRepairBoard82 : NineOuterBoard where
  s := nineOuterRepairShape82
  cases := nineOuterRepairCases82
  routes := nineOuterRepairRoutes82
  checked := by decide +kernel

#print axioms nineOuterRepairBoard82
end UnionClosedBoundary.FiniteMask
