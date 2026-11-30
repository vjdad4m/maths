import CardinalityNineOuterRepair87Data
import CardinalityNineOuterRepair87C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes87 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases87 : Array (NineOuterCase nineOuterRepairShape87) := #[nineOuterRepairCase87_0, nineOuterRepairCase87_1, nineOuterRepairCase87_2]

def nineOuterRepairBoard87 : NineOuterBoard where
  s := nineOuterRepairShape87
  cases := nineOuterRepairCases87
  routes := nineOuterRepairRoutes87
  checked := by decide +kernel

#print axioms nineOuterRepairBoard87
end UnionClosedBoundary.FiniteMask
