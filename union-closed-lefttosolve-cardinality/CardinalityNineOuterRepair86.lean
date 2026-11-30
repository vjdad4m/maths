import CardinalityNineOuterRepair86Data
import CardinalityNineOuterRepair86C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes86 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases86 : Array (NineOuterCase nineOuterRepairShape86) := #[nineOuterRepairCase86_0, nineOuterRepairCase86_1, nineOuterRepairCase86_2]

def nineOuterRepairBoard86 : NineOuterBoard where
  s := nineOuterRepairShape86
  cases := nineOuterRepairCases86
  routes := nineOuterRepairRoutes86
  checked := by decide +kernel

#print axioms nineOuterRepairBoard86
end UnionClosedBoundary.FiniteMask
