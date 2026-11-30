import CardinalityNineOuterRepair101Data
import CardinalityNineOuterRepair101C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes101 : NineOuterRoutes := [
  (471,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(0,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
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
private def nineOuterRepairCases101 : Array (NineOuterCase nineOuterRepairShape101) := #[nineOuterRepairCase101_0, nineOuterRepairCase101_1, nineOuterRepairCase101_2]

def nineOuterRepairBoard101 : NineOuterBoard where
  s := nineOuterRepairShape101
  cases := nineOuterRepairCases101
  routes := nineOuterRepairRoutes101
  checked := by decide +kernel

#print axioms nineOuterRepairBoard101
end UnionClosedBoundary.FiniteMask
