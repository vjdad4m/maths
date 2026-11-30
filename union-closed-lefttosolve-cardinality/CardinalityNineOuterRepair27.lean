import CardinalityNineOuterRepair27Data
import CardinalityNineOuterRepair27C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes27 : NineOuterRoutes := [
  (491,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases27 : Array (NineOuterCase nineOuterRepairShape27) := #[nineOuterRepairCase27_0, nineOuterRepairCase27_1, nineOuterRepairCase27_2]

def nineOuterRepairBoard27 : NineOuterBoard where
  s := nineOuterRepairShape27
  cases := nineOuterRepairCases27
  routes := nineOuterRepairRoutes27
  checked := by decide +kernel

#print axioms nineOuterRepairBoard27
end UnionClosedBoundary.FiniteMask
