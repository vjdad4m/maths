import CardinalityNineOuterRepair0Data
import CardinalityNineOuterRepair0C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes0 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(0,[0, 1, 2, 7, 8, 3, 4, 5, 6]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases0 : Array (NineOuterCase nineOuterRepairShape0) := #[nineOuterRepairCase0_0, nineOuterRepairCase0_1, nineOuterRepairCase0_2]

def nineOuterRepairBoard0 : NineOuterBoard where
  s := nineOuterRepairShape0
  cases := nineOuterRepairCases0
  routes := nineOuterRepairRoutes0
  checked := by decide +kernel

#print axioms nineOuterRepairBoard0
end UnionClosedBoundary.FiniteMask
