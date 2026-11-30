import CardinalityNineOuterRepair64Data
import CardinalityNineOuterRepair64C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes64 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases64 : Array (NineOuterCase nineOuterRepairShape64) := #[nineOuterRepairCase64_0, nineOuterRepairCase64_1, nineOuterRepairCase64_2, nineOuterRepairCase64_3, nineOuterRepairCase64_4, nineOuterRepairCase64_5]

def nineOuterRepairBoard64 : NineOuterBoard where
  s := nineOuterRepairShape64
  cases := nineOuterRepairCases64
  routes := nineOuterRepairRoutes64
  checked := by decide +kernel

#print axioms nineOuterRepairBoard64
end UnionClosedBoundary.FiniteMask
