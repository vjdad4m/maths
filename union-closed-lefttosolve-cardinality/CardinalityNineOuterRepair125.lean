import CardinalityNineOuterRepair125Data
import CardinalityNineOuterRepair125C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes125 : NineOuterRoutes := [
  (191,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (439,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (443,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (445,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (446,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(0,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (487,[
    (512,(0,[0, 1, 2, 6, 8, 7, 3, 4, 5]))]),
  (499,[
    (512,(2,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (501,[
    (512,(2,[0, 2, 1, 6, 7, 8, 3, 4, 5]))]),
  (502,[
    (512,(2,[2, 0, 1, 6, 7, 8, 3, 4, 5]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases125 : Array (NineOuterCase nineOuterRepairShape125) := #[nineOuterRepairCase125_0, nineOuterRepairCase125_1, nineOuterRepairCase125_2, nineOuterRepairCase125_3]

def nineOuterRepairBoard125 : NineOuterBoard where
  s := nineOuterRepairShape125
  cases := nineOuterRepairCases125
  routes := nineOuterRepairRoutes125
  checked := by decide +kernel

#print axioms nineOuterRepairBoard125
end UnionClosedBoundary.FiniteMask
