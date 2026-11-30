import CardinalityNineOuterRepair50Data
import CardinalityNineOuterRepair50C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes50 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (445,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (493,[
    (512,(1,[0, 1, 2, 3, 6, 4, 5, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 6, 3, 4, 5, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 6, 2, 3, 4, 5, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases50 : Array (NineOuterCase nineOuterRepairShape50) := #[nineOuterRepairCase50_0, nineOuterRepairCase50_1, nineOuterRepairCase50_2]

def nineOuterRepairBoard50 : NineOuterBoard where
  s := nineOuterRepairShape50
  cases := nineOuterRepairCases50
  routes := nineOuterRepairRoutes50
  checked := by decide +kernel

#print axioms nineOuterRepairBoard50
end UnionClosedBoundary.FiniteMask
