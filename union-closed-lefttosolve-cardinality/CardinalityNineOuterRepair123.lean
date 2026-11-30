import CardinalityNineOuterRepair123Data
import CardinalityNineOuterRepair123C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes123 : NineOuterRoutes := [
  (463,[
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
private def nineOuterRepairCases123 : Array (NineOuterCase nineOuterRepairShape123) := #[nineOuterRepairCase123_0, nineOuterRepairCase123_1, nineOuterRepairCase123_2]

def nineOuterRepairBoard123 : NineOuterBoard where
  s := nineOuterRepairShape123
  cases := nineOuterRepairCases123
  routes := nineOuterRepairRoutes123
  checked := by decide +kernel

#print axioms nineOuterRepairBoard123
end UnionClosedBoundary.FiniteMask
