import CardinalityNineOuterRepair35Data
import CardinalityNineOuterRepair35C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes35 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases35 : Array (NineOuterCase nineOuterRepairShape35) := #[nineOuterRepairCase35_0]

def nineOuterRepairBoard35 : NineOuterBoard where
  s := nineOuterRepairShape35
  cases := nineOuterRepairCases35
  routes := nineOuterRepairRoutes35
  checked := by decide +kernel

#print axioms nineOuterRepairBoard35
end UnionClosedBoundary.FiniteMask
