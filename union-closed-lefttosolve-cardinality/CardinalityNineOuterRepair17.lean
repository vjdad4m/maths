import CardinalityNineOuterRepair17Data
import CardinalityNineOuterRepair17C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes17 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases17 : Array (NineOuterCase nineOuterRepairShape17) := #[nineOuterRepairCase17_0]

def nineOuterRepairBoard17 : NineOuterBoard where
  s := nineOuterRepairShape17
  cases := nineOuterRepairCases17
  routes := nineOuterRepairRoutes17
  checked := by decide +kernel

#print axioms nineOuterRepairBoard17
end UnionClosedBoundary.FiniteMask
