import CardinalityNineOuterRepair5Data
import CardinalityNineOuterRepair5C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes5 : NineOuterRoutes := [
  (505,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases5 : Array (NineOuterCase nineOuterRepairShape5) := #[nineOuterRepairCase5_0, nineOuterRepairCase5_1]

def nineOuterRepairBoard5 : NineOuterBoard where
  s := nineOuterRepairShape5
  cases := nineOuterRepairCases5
  routes := nineOuterRepairRoutes5
  checked := by decide +kernel

#print axioms nineOuterRepairBoard5
end UnionClosedBoundary.FiniteMask
