import CardinalityNineOuterRepair127Data
import CardinalityNineOuterRepair127C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes127 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(1,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(1,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 3, 4, 2, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 3, 1, 4, 2, 5, 6, 7, 8]))]),
  (502,[
    (512,(1,[3, 0, 1, 4, 2, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[3, 0, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[3, 4, 0, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases127 : Array (NineOuterCase nineOuterRepairShape127) := #[nineOuterRepairCase127_0, nineOuterRepairCase127_1]

def nineOuterRepairBoard127 : NineOuterBoard where
  s := nineOuterRepairShape127
  cases := nineOuterRepairCases127
  routes := nineOuterRepairRoutes127
  checked := by decide +kernel

#print axioms nineOuterRepairBoard127
end UnionClosedBoundary.FiniteMask
