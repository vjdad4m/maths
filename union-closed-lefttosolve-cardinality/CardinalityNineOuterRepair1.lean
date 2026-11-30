import CardinalityNineOuterRepair1Data
import CardinalityNineOuterRepair1C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes1 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases1 : Array (NineOuterCase nineOuterRepairShape1) := #[nineOuterRepairCase1_0, nineOuterRepairCase1_1, nineOuterRepairCase1_2]

def nineOuterRepairBoard1 : NineOuterBoard where
  s := nineOuterRepairShape1
  cases := nineOuterRepairCases1
  routes := nineOuterRepairRoutes1
  checked := by decide +kernel

#print axioms nineOuterRepairBoard1
end UnionClosedBoundary.FiniteMask
