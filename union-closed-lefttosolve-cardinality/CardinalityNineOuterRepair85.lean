import CardinalityNineOuterRepair85Data
import CardinalityNineOuterRepair85C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes85 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases85 : Array (NineOuterCase nineOuterRepairShape85) := #[nineOuterRepairCase85_0, nineOuterRepairCase85_1, nineOuterRepairCase85_2, nineOuterRepairCase85_3]

def nineOuterRepairBoard85 : NineOuterBoard where
  s := nineOuterRepairShape85
  cases := nineOuterRepairCases85
  routes := nineOuterRepairRoutes85
  checked := by decide +kernel

#print axioms nineOuterRepairBoard85
end UnionClosedBoundary.FiniteMask
