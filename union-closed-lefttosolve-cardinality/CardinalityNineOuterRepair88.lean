import CardinalityNineOuterRepair88Data
import CardinalityNineOuterRepair88C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes88 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases88 : Array (NineOuterCase nineOuterRepairShape88) := #[nineOuterRepairCase88_0, nineOuterRepairCase88_1, nineOuterRepairCase88_2]

def nineOuterRepairBoard88 : NineOuterBoard where
  s := nineOuterRepairShape88
  cases := nineOuterRepairCases88
  routes := nineOuterRepairRoutes88
  checked := by decide +kernel

#print axioms nineOuterRepairBoard88
end UnionClosedBoundary.FiniteMask
