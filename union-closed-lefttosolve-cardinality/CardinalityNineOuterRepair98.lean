import CardinalityNineOuterRepair98Data
import CardinalityNineOuterRepair98C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes98 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 2, 3, 1, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[2, 0, 3, 1, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases98 : Array (NineOuterCase nineOuterRepairShape98) := #[nineOuterRepairCase98_0, nineOuterRepairCase98_1, nineOuterRepairCase98_2]

def nineOuterRepairBoard98 : NineOuterBoard where
  s := nineOuterRepairShape98
  cases := nineOuterRepairCases98
  routes := nineOuterRepairRoutes98
  checked := by decide +kernel

#print axioms nineOuterRepairBoard98
end UnionClosedBoundary.FiniteMask
