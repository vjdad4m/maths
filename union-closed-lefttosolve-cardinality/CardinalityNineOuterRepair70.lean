import CardinalityNineOuterRepair70Data
import CardinalityNineOuterRepair70C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes70 : NineOuterRoutes := [
  (191,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (439,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (446,[
    (512,(1,[3, 4, 5, 0, 1, 2, 6, 7, 8]))]),
  (471,[
    (512,(0,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (487,[
    (512,(0,[0, 1, 2, 6, 8, 7, 3, 4, 5]))]),
  (502,[
    (512,(1,[3, 4, 5, 6, 7, 8, 0, 1, 2]))]),
  (506,[
    (512,(0,[6, 7, 8, 0, 1, 2, 3, 4, 5]))]),
  (508,[
    (512,(0,[6, 8, 7, 0, 1, 2, 3, 4, 5]))])]
private def nineOuterRepairCases70 : Array (NineOuterCase nineOuterRepairShape70) := #[nineOuterRepairCase70_0, nineOuterRepairCase70_1]

def nineOuterRepairBoard70 : NineOuterBoard where
  s := nineOuterRepairShape70
  cases := nineOuterRepairCases70
  routes := nineOuterRepairRoutes70
  checked := by decide +kernel

#print axioms nineOuterRepairBoard70
end UnionClosedBoundary.FiniteMask
