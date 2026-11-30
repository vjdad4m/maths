import CardinalityNineOuterRepair7Data
import CardinalityNineOuterRepair7C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes7 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases7 : Array (NineOuterCase nineOuterRepairShape7) := #[nineOuterRepairCase7_0, nineOuterRepairCase7_1, nineOuterRepairCase7_2]

def nineOuterRepairBoard7 : NineOuterBoard where
  s := nineOuterRepairShape7
  cases := nineOuterRepairCases7
  routes := nineOuterRepairRoutes7
  checked := by decide +kernel

#print axioms nineOuterRepairBoard7
end UnionClosedBoundary.FiniteMask
