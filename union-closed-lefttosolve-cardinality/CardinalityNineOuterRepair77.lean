import CardinalityNineOuterRepair77Data
import CardinalityNineOuterRepair77C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes77 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (475,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 5, 3, 4, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases77 : Array (NineOuterCase nineOuterRepairShape77) := #[nineOuterRepairCase77_0, nineOuterRepairCase77_1, nineOuterRepairCase77_2, nineOuterRepairCase77_3]

def nineOuterRepairBoard77 : NineOuterBoard where
  s := nineOuterRepairShape77
  cases := nineOuterRepairCases77
  routes := nineOuterRepairRoutes77
  checked := by decide +kernel

#print axioms nineOuterRepairBoard77
end UnionClosedBoundary.FiniteMask
