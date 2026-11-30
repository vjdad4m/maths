import CardinalityNineOuterRepair39Data
import CardinalityNineOuterRepair39C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes39 : NineOuterRoutes := [
  (501,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases39 : Array (NineOuterCase nineOuterRepairShape39) := #[nineOuterRepairCase39_0, nineOuterRepairCase39_1]

def nineOuterRepairBoard39 : NineOuterBoard where
  s := nineOuterRepairShape39
  cases := nineOuterRepairCases39
  routes := nineOuterRepairRoutes39
  checked := by decide +kernel

#print axioms nineOuterRepairBoard39
end UnionClosedBoundary.FiniteMask
