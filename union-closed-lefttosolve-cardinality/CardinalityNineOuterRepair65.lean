import CardinalityNineOuterRepair65Data
import CardinalityNineOuterRepair65C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes65 : NineOuterRoutes := [
  (471,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(0,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases65 : Array (NineOuterCase nineOuterRepairShape65) := #[nineOuterRepairCase65_0, nineOuterRepairCase65_1, nineOuterRepairCase65_2, nineOuterRepairCase65_3, nineOuterRepairCase65_4]

def nineOuterRepairBoard65 : NineOuterBoard where
  s := nineOuterRepairShape65
  cases := nineOuterRepairCases65
  routes := nineOuterRepairRoutes65
  checked := by decide +kernel

#print axioms nineOuterRepairBoard65
end UnionClosedBoundary.FiniteMask
