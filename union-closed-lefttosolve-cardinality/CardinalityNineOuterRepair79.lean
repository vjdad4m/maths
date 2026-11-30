import CardinalityNineOuterRepair79Data
import CardinalityNineOuterRepair79C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes79 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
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
private def nineOuterRepairCases79 : Array (NineOuterCase nineOuterRepairShape79) := #[nineOuterRepairCase79_0, nineOuterRepairCase79_1, nineOuterRepairCase79_2, nineOuterRepairCase79_3]

def nineOuterRepairBoard79 : NineOuterBoard where
  s := nineOuterRepairShape79
  cases := nineOuterRepairCases79
  routes := nineOuterRepairRoutes79
  checked := by decide +kernel

#print axioms nineOuterRepairBoard79
end UnionClosedBoundary.FiniteMask
