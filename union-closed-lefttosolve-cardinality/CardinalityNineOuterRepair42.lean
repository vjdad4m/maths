import CardinalityNineOuterRepair42Data
import CardinalityNineOuterRepair42C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes42 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases42 : Array (NineOuterCase nineOuterRepairShape42) := #[nineOuterRepairCase42_0, nineOuterRepairCase42_1, nineOuterRepairCase42_2]

def nineOuterRepairBoard42 : NineOuterBoard where
  s := nineOuterRepairShape42
  cases := nineOuterRepairCases42
  routes := nineOuterRepairRoutes42
  checked := by decide +kernel

#print axioms nineOuterRepairBoard42
end UnionClosedBoundary.FiniteMask
