import CardinalityNineOuterRepair15Data
import CardinalityNineOuterRepair15C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes15 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases15 : Array (NineOuterCase nineOuterRepairShape15) := #[nineOuterRepairCase15_0]

def nineOuterRepairBoard15 : NineOuterBoard where
  s := nineOuterRepairShape15
  cases := nineOuterRepairCases15
  routes := nineOuterRepairRoutes15
  checked := by decide +kernel

#print axioms nineOuterRepairBoard15
end UnionClosedBoundary.FiniteMask
