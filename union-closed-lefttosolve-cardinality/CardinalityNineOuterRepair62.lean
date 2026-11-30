import CardinalityNineOuterRepair62Data
import CardinalityNineOuterRepair62C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes62 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases62 : Array (NineOuterCase nineOuterRepairShape62) := #[nineOuterRepairCase62_0, nineOuterRepairCase62_1, nineOuterRepairCase62_2, nineOuterRepairCase62_3]

def nineOuterRepairBoard62 : NineOuterBoard where
  s := nineOuterRepairShape62
  cases := nineOuterRepairCases62
  routes := nineOuterRepairRoutes62
  checked := by decide +kernel

#print axioms nineOuterRepairBoard62
end UnionClosedBoundary.FiniteMask
