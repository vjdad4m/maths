import CardinalityNineOuterRepair16Data
import CardinalityNineOuterRepair16C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes16 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases16 : Array (NineOuterCase nineOuterRepairShape16) := #[nineOuterRepairCase16_0, nineOuterRepairCase16_1]

def nineOuterRepairBoard16 : NineOuterBoard where
  s := nineOuterRepairShape16
  cases := nineOuterRepairCases16
  routes := nineOuterRepairRoutes16
  checked := by decide +kernel

#print axioms nineOuterRepairBoard16
end UnionClosedBoundary.FiniteMask
