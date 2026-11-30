import CardinalityNineOuterRepair30Data
import CardinalityNineOuterRepair30C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes30 : NineOuterRoutes := [
  (475,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(0,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 2, 5, 3, 4, 6, 7, 8]))]),
  (506,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases30 : Array (NineOuterCase nineOuterRepairShape30) := #[nineOuterRepairCase30_0, nineOuterRepairCase30_1, nineOuterRepairCase30_2]

def nineOuterRepairBoard30 : NineOuterBoard where
  s := nineOuterRepairShape30
  cases := nineOuterRepairCases30
  routes := nineOuterRepairRoutes30
  checked := by decide +kernel

#print axioms nineOuterRepairBoard30
end UnionClosedBoundary.FiniteMask
