import CardinalityNineOuterRepair11Data
import CardinalityNineOuterRepair11C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes11 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (502,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[3, 4, 5, 0, 1, 2, 6, 7, 8]))]),
  (508,[
    (512,(1,[3, 5, 4, 0, 1, 2, 6, 7, 8]))])]
private def nineOuterRepairCases11 : Array (NineOuterCase nineOuterRepairShape11) := #[nineOuterRepairCase11_0, nineOuterRepairCase11_1, nineOuterRepairCase11_2]

def nineOuterRepairBoard11 : NineOuterBoard where
  s := nineOuterRepairShape11
  cases := nineOuterRepairCases11
  routes := nineOuterRepairRoutes11
  checked := by decide +kernel

#print axioms nineOuterRepairBoard11
end UnionClosedBoundary.FiniteMask
