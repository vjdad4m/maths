import CardinalityNineOuterRepair90Data
import CardinalityNineOuterRepair90C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes90 : NineOuterRoutes := [
  (239,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (367,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 8, 5, 6, 7]))]),
  (493,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases90 : Array (NineOuterCase nineOuterRepairShape90) := #[nineOuterRepairCase90_0, nineOuterRepairCase90_1, nineOuterRepairCase90_2, nineOuterRepairCase90_3, nineOuterRepairCase90_4]

def nineOuterRepairBoard90 : NineOuterBoard where
  s := nineOuterRepairShape90
  cases := nineOuterRepairCases90
  routes := nineOuterRepairRoutes90
  checked := by decide +kernel

#print axioms nineOuterRepairBoard90
end UnionClosedBoundary.FiniteMask
