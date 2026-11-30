import CardinalityNineOuterRepair109Data
import CardinalityNineOuterRepair109C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes109 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(1,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases109 : Array (NineOuterCase nineOuterRepairShape109) := #[nineOuterRepairCase109_0, nineOuterRepairCase109_1, nineOuterRepairCase109_2]

def nineOuterRepairBoard109 : NineOuterBoard where
  s := nineOuterRepairShape109
  cases := nineOuterRepairCases109
  routes := nineOuterRepairRoutes109
  checked := by decide +kernel

#print axioms nineOuterRepairBoard109
end UnionClosedBoundary.FiniteMask
