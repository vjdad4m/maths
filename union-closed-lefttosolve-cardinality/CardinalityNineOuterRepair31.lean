import CardinalityNineOuterRepair31Data
import CardinalityNineOuterRepair31C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes31 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (439,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 6, 4, 5, 7, 8]))]),
  (502,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 2, 1, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases31 : Array (NineOuterCase nineOuterRepairShape31) := #[nineOuterRepairCase31_0, nineOuterRepairCase31_1, nineOuterRepairCase31_2, nineOuterRepairCase31_3]

def nineOuterRepairBoard31 : NineOuterBoard where
  s := nineOuterRepairShape31
  cases := nineOuterRepairCases31
  routes := nineOuterRepairRoutes31
  checked := by decide +kernel

#print axioms nineOuterRepairBoard31
end UnionClosedBoundary.FiniteMask
