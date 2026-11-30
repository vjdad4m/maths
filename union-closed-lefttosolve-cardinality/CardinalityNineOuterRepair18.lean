import CardinalityNineOuterRepair18Data
import CardinalityNineOuterRepair18C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes18 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases18 : Array (NineOuterCase nineOuterRepairShape18) := #[nineOuterRepairCase18_0]

def nineOuterRepairBoard18 : NineOuterBoard where
  s := nineOuterRepairShape18
  cases := nineOuterRepairCases18
  routes := nineOuterRepairRoutes18
  checked := by decide +kernel

#print axioms nineOuterRepairBoard18
end UnionClosedBoundary.FiniteMask
