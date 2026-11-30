import CardinalityNineOuterRepair2Data
import CardinalityNineOuterRepair2C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes2 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases2 : Array (NineOuterCase nineOuterRepairShape2) := #[nineOuterRepairCase2_0, nineOuterRepairCase2_1]

def nineOuterRepairBoard2 : NineOuterBoard where
  s := nineOuterRepairShape2
  cases := nineOuterRepairCases2
  routes := nineOuterRepairRoutes2
  checked := by decide +kernel

#print axioms nineOuterRepairBoard2
end UnionClosedBoundary.FiniteMask
