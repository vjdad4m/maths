import CardinalityNineOuterRepair67Data
import CardinalityNineOuterRepair67C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes67 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(2,[2, 3, 0, 1, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(2,[2, 3, 4, 5, 0, 1, 6, 7, 8]))]),
  (508,[
    (512,(1,[4, 5, 0, 1, 2, 3, 6, 7, 8]))])]
private def nineOuterRepairCases67 : Array (NineOuterCase nineOuterRepairShape67) := #[nineOuterRepairCase67_0, nineOuterRepairCase67_1, nineOuterRepairCase67_2]

def nineOuterRepairBoard67 : NineOuterBoard where
  s := nineOuterRepairShape67
  cases := nineOuterRepairCases67
  routes := nineOuterRepairRoutes67
  checked := by decide +kernel

#print axioms nineOuterRepairBoard67
end UnionClosedBoundary.FiniteMask
