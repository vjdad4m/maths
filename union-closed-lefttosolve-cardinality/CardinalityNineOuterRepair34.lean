import CardinalityNineOuterRepair34Data
import CardinalityNineOuterRepair34C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes34 : NineOuterRoutes := [
  (508,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases34 : Array (NineOuterCase nineOuterRepairShape34) := #[nineOuterRepairCase34_0]

def nineOuterRepairBoard34 : NineOuterBoard where
  s := nineOuterRepairShape34
  cases := nineOuterRepairCases34
  routes := nineOuterRepairRoutes34
  checked := by decide +kernel

#print axioms nineOuterRepairBoard34
end UnionClosedBoundary.FiniteMask
