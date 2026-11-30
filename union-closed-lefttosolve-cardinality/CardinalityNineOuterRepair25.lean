import CardinalityNineOuterRepair25Data
import CardinalityNineOuterRepair25C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes25 : NineOuterRoutes := [
  (493,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases25 : Array (NineOuterCase nineOuterRepairShape25) := #[nineOuterRepairCase25_0, nineOuterRepairCase25_1]

def nineOuterRepairBoard25 : NineOuterBoard where
  s := nineOuterRepairShape25
  cases := nineOuterRepairCases25
  routes := nineOuterRepairRoutes25
  checked := by decide +kernel

#print axioms nineOuterRepairBoard25
end UnionClosedBoundary.FiniteMask
