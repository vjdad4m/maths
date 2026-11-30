import CardinalityNineOuterRepair122Data
import CardinalityNineOuterRepair122C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes122 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(2,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(2,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(2,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(3,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(3,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 2, 3, 1, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[2, 0, 3, 1, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases122 : Array (NineOuterCase nineOuterRepairShape122) := #[nineOuterRepairCase122_0, nineOuterRepairCase122_1, nineOuterRepairCase122_2, nineOuterRepairCase122_3]

def nineOuterRepairBoard122 : NineOuterBoard where
  s := nineOuterRepairShape122
  cases := nineOuterRepairCases122
  routes := nineOuterRepairRoutes122
  checked := by decide +kernel

#print axioms nineOuterRepairBoard122
end UnionClosedBoundary.FiniteMask
