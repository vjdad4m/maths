import CardinalityNineOuterRepair9Data
import CardinalityNineOuterRepair9C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes9 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases9 : Array (NineOuterCase nineOuterRepairShape9) := #[nineOuterRepairCase9_0, nineOuterRepairCase9_1, nineOuterRepairCase9_2]

def nineOuterRepairBoard9 : NineOuterBoard where
  s := nineOuterRepairShape9
  cases := nineOuterRepairCases9
  routes := nineOuterRepairRoutes9
  checked := by decide +kernel

#print axioms nineOuterRepairBoard9
end UnionClosedBoundary.FiniteMask
