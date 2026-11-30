import CardinalityNineOuterRepair74Data
import CardinalityNineOuterRepair74C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes74 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases74 : Array (NineOuterCase nineOuterRepairShape74) := #[nineOuterRepairCase74_0, nineOuterRepairCase74_1, nineOuterRepairCase74_2, nineOuterRepairCase74_3]

def nineOuterRepairBoard74 : NineOuterBoard where
  s := nineOuterRepairShape74
  cases := nineOuterRepairCases74
  routes := nineOuterRepairRoutes74
  checked := by decide +kernel

#print axioms nineOuterRepairBoard74
end UnionClosedBoundary.FiniteMask
