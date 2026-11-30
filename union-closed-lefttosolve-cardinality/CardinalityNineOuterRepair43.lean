import CardinalityNineOuterRepair43Data
import CardinalityNineOuterRepair43C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes43 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases43 : Array (NineOuterCase nineOuterRepairShape43) := #[nineOuterRepairCase43_0, nineOuterRepairCase43_1]

def nineOuterRepairBoard43 : NineOuterBoard where
  s := nineOuterRepairShape43
  cases := nineOuterRepairCases43
  routes := nineOuterRepairRoutes43
  checked := by decide +kernel

#print axioms nineOuterRepairBoard43
end UnionClosedBoundary.FiniteMask
