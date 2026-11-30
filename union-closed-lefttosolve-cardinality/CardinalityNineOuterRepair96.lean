import CardinalityNineOuterRepair96Data
import CardinalityNineOuterRepair96C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes96 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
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
private def nineOuterRepairCases96 : Array (NineOuterCase nineOuterRepairShape96) := #[nineOuterRepairCase96_0, nineOuterRepairCase96_1, nineOuterRepairCase96_2, nineOuterRepairCase96_3]

def nineOuterRepairBoard96 : NineOuterBoard where
  s := nineOuterRepairShape96
  cases := nineOuterRepairCases96
  routes := nineOuterRepairRoutes96
  checked := by decide +kernel

#print axioms nineOuterRepairBoard96
end UnionClosedBoundary.FiniteMask
