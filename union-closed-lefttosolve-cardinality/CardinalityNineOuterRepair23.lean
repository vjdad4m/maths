import CardinalityNineOuterRepair23Data
import CardinalityNineOuterRepair23C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes23 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases23 : Array (NineOuterCase nineOuterRepairShape23) := #[nineOuterRepairCase23_0, nineOuterRepairCase23_1, nineOuterRepairCase23_2]

def nineOuterRepairBoard23 : NineOuterBoard where
  s := nineOuterRepairShape23
  cases := nineOuterRepairCases23
  routes := nineOuterRepairRoutes23
  checked := by decide +kernel

#print axioms nineOuterRepairBoard23
end UnionClosedBoundary.FiniteMask
