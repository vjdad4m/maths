import CardinalityNineOuterRepair26Data
import CardinalityNineOuterRepair26C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes26 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases26 : Array (NineOuterCase nineOuterRepairShape26) := #[nineOuterRepairCase26_0, nineOuterRepairCase26_1, nineOuterRepairCase26_2, nineOuterRepairCase26_3]

def nineOuterRepairBoard26 : NineOuterBoard where
  s := nineOuterRepairShape26
  cases := nineOuterRepairCases26
  routes := nineOuterRepairRoutes26
  checked := by decide +kernel

#print axioms nineOuterRepairBoard26
end UnionClosedBoundary.FiniteMask
