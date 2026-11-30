import CardinalityNineOuterRepair52Data
import CardinalityNineOuterRepair52C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes52 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases52 : Array (NineOuterCase nineOuterRepairShape52) := #[nineOuterRepairCase52_0]

def nineOuterRepairBoard52 : NineOuterBoard where
  s := nineOuterRepairShape52
  cases := nineOuterRepairCases52
  routes := nineOuterRepairRoutes52
  checked := by decide +kernel

#print axioms nineOuterRepairBoard52
end UnionClosedBoundary.FiniteMask
