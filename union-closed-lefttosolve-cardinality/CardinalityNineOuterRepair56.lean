import CardinalityNineOuterRepair56Data
import CardinalityNineOuterRepair56C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes56 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(0,[0, 1, 2, 7, 8, 3, 4, 5, 6]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases56 : Array (NineOuterCase nineOuterRepairShape56) := #[nineOuterRepairCase56_0, nineOuterRepairCase56_1]

def nineOuterRepairBoard56 : NineOuterBoard where
  s := nineOuterRepairShape56
  cases := nineOuterRepairCases56
  routes := nineOuterRepairRoutes56
  checked := by decide +kernel

#print axioms nineOuterRepairBoard56
end UnionClosedBoundary.FiniteMask
