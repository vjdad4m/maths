import CardinalityNineOuterRepair130Data
import CardinalityNineOuterRepair130C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes130 : NineOuterRoutes := [
  (223,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (475,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (478,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(4,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(4,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(5,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases130 : Array (NineOuterCase nineOuterRepairShape130) := #[nineOuterRepairCase130_0, nineOuterRepairCase130_1, nineOuterRepairCase130_2, nineOuterRepairCase130_3, nineOuterRepairCase130_4, nineOuterRepairCase130_5]

def nineOuterRepairBoard130 : NineOuterBoard where
  s := nineOuterRepairShape130
  cases := nineOuterRepairCases130
  routes := nineOuterRepairRoutes130
  checked := by decide +kernel

#print axioms nineOuterRepairBoard130
end UnionClosedBoundary.FiniteMask
