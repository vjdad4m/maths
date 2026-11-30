import CardinalityNineOuterRepair66Data
import CardinalityNineOuterRepair66C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes66 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (431,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (493,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 4, 5, 6, 1, 2, 3, 7, 8]))]),
  (505,[
    (512,(1,[0, 4, 6, 5, 1, 2, 3, 7, 8]))]),
  (508,[
    (512,(3,[0, 4, 5, 6, 1, 2, 3, 7, 8]))])]
private def nineOuterRepairCases66 : Array (NineOuterCase nineOuterRepairShape66) := #[nineOuterRepairCase66_0, nineOuterRepairCase66_1, nineOuterRepairCase66_2, nineOuterRepairCase66_3]

def nineOuterRepairBoard66 : NineOuterBoard where
  s := nineOuterRepairShape66
  cases := nineOuterRepairCases66
  routes := nineOuterRepairRoutes66
  checked := by decide +kernel

#print axioms nineOuterRepairBoard66
end UnionClosedBoundary.FiniteMask
