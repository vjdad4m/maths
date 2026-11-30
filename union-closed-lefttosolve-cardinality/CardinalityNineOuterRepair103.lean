import CardinalityNineOuterRepair103Data
import CardinalityNineOuterRepair103C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes103 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 4, 5, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases103 : Array (NineOuterCase nineOuterRepairShape103) := #[nineOuterRepairCase103_0, nineOuterRepairCase103_1, nineOuterRepairCase103_2, nineOuterRepairCase103_3]

def nineOuterRepairBoard103 : NineOuterBoard where
  s := nineOuterRepairShape103
  cases := nineOuterRepairCases103
  routes := nineOuterRepairRoutes103
  checked := by decide +kernel

#print axioms nineOuterRepairBoard103
end UnionClosedBoundary.FiniteMask
