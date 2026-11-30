import CardinalityNineOuterRepair57Data
import CardinalityNineOuterRepair57C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes57 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 3, 4, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases57 : Array (NineOuterCase nineOuterRepairShape57) := #[nineOuterRepairCase57_0, nineOuterRepairCase57_1, nineOuterRepairCase57_2, nineOuterRepairCase57_3]

def nineOuterRepairBoard57 : NineOuterBoard where
  s := nineOuterRepairShape57
  cases := nineOuterRepairCases57
  routes := nineOuterRepairRoutes57
  checked := by decide +kernel

#print axioms nineOuterRepairBoard57
end UnionClosedBoundary.FiniteMask
