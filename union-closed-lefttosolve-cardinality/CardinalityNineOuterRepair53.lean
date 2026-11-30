import CardinalityNineOuterRepair53Data
import CardinalityNineOuterRepair53C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes53 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases53 : Array (NineOuterCase nineOuterRepairShape53) := #[nineOuterRepairCase53_0]

def nineOuterRepairBoard53 : NineOuterBoard where
  s := nineOuterRepairShape53
  cases := nineOuterRepairCases53
  routes := nineOuterRepairRoutes53
  checked := by decide +kernel

#print axioms nineOuterRepairBoard53
end UnionClosedBoundary.FiniteMask
