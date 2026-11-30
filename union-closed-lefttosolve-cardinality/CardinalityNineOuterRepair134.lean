import CardinalityNineOuterRepair134Data
import CardinalityNineOuterRepair134C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes134 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (475,[
    (512,(1,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (477,[
    (512,(1,[0, 4, 1, 2, 3, 5, 6, 7, 8]))]),
  (478,[
    (512,(1,[4, 0, 1, 2, 3, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 4, 5, 3, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 4, 2, 5, 3, 6, 7, 8]))]),
  (493,[
    (512,(1,[0, 4, 1, 2, 5, 3, 6, 7, 8]))]),
  (494,[
    (512,(1,[4, 0, 1, 2, 5, 3, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 4, 1, 5, 2, 3, 6, 7, 8]))]),
  (502,[
    (512,(1,[4, 0, 1, 5, 2, 3, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 4, 5, 1, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(1,[4, 0, 5, 1, 2, 3, 6, 7, 8]))]),
  (508,[
    (512,(1,[4, 5, 0, 1, 2, 3, 6, 7, 8]))])]
private def nineOuterRepairCases134 : Array (NineOuterCase nineOuterRepairShape134) := #[nineOuterRepairCase134_0, nineOuterRepairCase134_1]

def nineOuterRepairBoard134 : NineOuterBoard where
  s := nineOuterRepairShape134
  cases := nineOuterRepairCases134
  routes := nineOuterRepairRoutes134
  checked := by decide +kernel

#print axioms nineOuterRepairBoard134
end UnionClosedBoundary.FiniteMask
