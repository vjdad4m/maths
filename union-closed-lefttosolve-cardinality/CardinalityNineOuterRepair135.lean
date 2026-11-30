import CardinalityNineOuterRepair135Data
import CardinalityNineOuterRepair135C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes135 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (475,[
    (512,(0,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (477,[
    (512,(0,[0, 4, 1, 2, 3, 5, 6, 7, 8]))]),
  (478,[
    (512,(0,[4, 0, 1, 2, 3, 5, 6, 7, 8]))]),
  (487,[
    (512,(0,[0, 1, 2, 4, 5, 3, 6, 7, 8]))]),
  (491,[
    (512,(0,[0, 1, 4, 2, 5, 3, 6, 7, 8]))]),
  (493,[
    (512,(0,[0, 4, 1, 2, 5, 3, 6, 7, 8]))]),
  (494,[
    (512,(0,[4, 0, 1, 2, 5, 3, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (501,[
    (512,(0,[0, 4, 1, 5, 2, 3, 6, 7, 8]))]),
  (502,[
    (512,(0,[4, 0, 1, 5, 2, 3, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 4, 5, 1, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(0,[4, 0, 5, 1, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(0,[4, 5, 0, 1, 2, 3, 6, 7, 8]))])]
private def nineOuterRepairCases135 : Array (NineOuterCase nineOuterRepairShape135) := #[nineOuterRepairCase135_0]

def nineOuterRepairBoard135 : NineOuterBoard where
  s := nineOuterRepairShape135
  cases := nineOuterRepairCases135
  routes := nineOuterRepairRoutes135
  checked := by decide +kernel

#print axioms nineOuterRepairBoard135
end UnionClosedBoundary.FiniteMask
