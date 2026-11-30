import CardinalityNineOuterRepair94Data
import CardinalityNineOuterRepair94C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes94 : NineOuterRoutes := [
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
  (501,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases94 : Array (NineOuterCase nineOuterRepairShape94) := #[nineOuterRepairCase94_0, nineOuterRepairCase94_1, nineOuterRepairCase94_2, nineOuterRepairCase94_3, nineOuterRepairCase94_4]

def nineOuterRepairBoard94 : NineOuterBoard where
  s := nineOuterRepairShape94
  cases := nineOuterRepairCases94
  routes := nineOuterRepairRoutes94
  checked := by decide +kernel

#print axioms nineOuterRepairBoard94
end UnionClosedBoundary.FiniteMask
