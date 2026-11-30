import CardinalityNineOuterRepair40Data
import CardinalityNineOuterRepair40C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes40 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(1,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 5, 3, 4, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 5, 2, 3, 4, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases40 : Array (NineOuterCase nineOuterRepairShape40) := #[nineOuterRepairCase40_0, nineOuterRepairCase40_1, nineOuterRepairCase40_2]

def nineOuterRepairBoard40 : NineOuterBoard where
  s := nineOuterRepairShape40
  cases := nineOuterRepairCases40
  routes := nineOuterRepairRoutes40
  checked := by decide +kernel

#print axioms nineOuterRepairBoard40
end UnionClosedBoundary.FiniteMask
