import CardinalityNineOuterRepair51Data
import CardinalityNineOuterRepair51C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes51 : NineOuterRoutes := [
  (247,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (375,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (439,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (471,[
    (512,(0,[0, 1, 2, 3, 4, 8, 5, 6, 7]))]),
  (487,[
    (512,(0,[0, 1, 2, 3, 8, 4, 5, 6, 7]))]),
  (502,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases51 : Array (NineOuterCase nineOuterRepairShape51) := #[nineOuterRepairCase51_0, nineOuterRepairCase51_1, nineOuterRepairCase51_2]

def nineOuterRepairBoard51 : NineOuterBoard where
  s := nineOuterRepairShape51
  cases := nineOuterRepairCases51
  routes := nineOuterRepairRoutes51
  checked := by decide +kernel

#print axioms nineOuterRepairBoard51
end UnionClosedBoundary.FiniteMask
