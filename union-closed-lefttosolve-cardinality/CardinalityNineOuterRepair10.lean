import CardinalityNineOuterRepair10Data
import CardinalityNineOuterRepair10C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes10 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases10 : Array (NineOuterCase nineOuterRepairShape10) := #[nineOuterRepairCase10_0, nineOuterRepairCase10_1, nineOuterRepairCase10_2, nineOuterRepairCase10_3]

def nineOuterRepairBoard10 : NineOuterBoard where
  s := nineOuterRepairShape10
  cases := nineOuterRepairCases10
  routes := nineOuterRepairRoutes10
  checked := by decide +kernel

#print axioms nineOuterRepairBoard10
end UnionClosedBoundary.FiniteMask
