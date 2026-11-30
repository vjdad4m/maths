import CardinalityNineOuterRepair100Data
import CardinalityNineOuterRepair100C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes100 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases100 : Array (NineOuterCase nineOuterRepairShape100) := #[nineOuterRepairCase100_0, nineOuterRepairCase100_1, nineOuterRepairCase100_2, nineOuterRepairCase100_3]

def nineOuterRepairBoard100 : NineOuterBoard where
  s := nineOuterRepairShape100
  cases := nineOuterRepairCases100
  routes := nineOuterRepairRoutes100
  checked := by decide +kernel

#print axioms nineOuterRepairBoard100
end UnionClosedBoundary.FiniteMask
