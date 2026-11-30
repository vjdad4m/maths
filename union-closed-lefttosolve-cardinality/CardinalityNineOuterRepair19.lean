import CardinalityNineOuterRepair19Data
import CardinalityNineOuterRepair19C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes19 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases19 : Array (NineOuterCase nineOuterRepairShape19) := #[nineOuterRepairCase19_0, nineOuterRepairCase19_1, nineOuterRepairCase19_2, nineOuterRepairCase19_3]

def nineOuterRepairBoard19 : NineOuterBoard where
  s := nineOuterRepairShape19
  cases := nineOuterRepairCases19
  routes := nineOuterRepairRoutes19
  checked := by decide +kernel

#print axioms nineOuterRepairBoard19
end UnionClosedBoundary.FiniteMask
