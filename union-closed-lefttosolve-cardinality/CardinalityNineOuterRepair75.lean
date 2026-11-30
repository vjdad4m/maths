import CardinalityNineOuterRepair75Data
import CardinalityNineOuterRepair75C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes75 : NineOuterRoutes := [
  (491,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases75 : Array (NineOuterCase nineOuterRepairShape75) := #[nineOuterRepairCase75_0, nineOuterRepairCase75_1, nineOuterRepairCase75_2]

def nineOuterRepairBoard75 : NineOuterBoard where
  s := nineOuterRepairShape75
  cases := nineOuterRepairCases75
  routes := nineOuterRepairRoutes75
  checked := by decide +kernel

#print axioms nineOuterRepairBoard75
end UnionClosedBoundary.FiniteMask
