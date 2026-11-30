import CardinalityNineOuterRepair8Data
import CardinalityNineOuterRepair8C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes8 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases8 : Array (NineOuterCase nineOuterRepairShape8) := #[nineOuterRepairCase8_0, nineOuterRepairCase8_1, nineOuterRepairCase8_2, nineOuterRepairCase8_3]

def nineOuterRepairBoard8 : NineOuterBoard where
  s := nineOuterRepairShape8
  cases := nineOuterRepairCases8
  routes := nineOuterRepairRoutes8
  checked := by decide +kernel

#print axioms nineOuterRepairBoard8
end UnionClosedBoundary.FiniteMask
