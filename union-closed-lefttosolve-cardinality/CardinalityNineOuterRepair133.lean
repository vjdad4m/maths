import CardinalityNineOuterRepair133Data
import CardinalityNineOuterRepair133C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes133 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (375,[
    (512,(1,[0, 1, 2, 5, 6, 3, 4, 7, 8]))]),
  (379,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (381,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (382,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (471,[
    (512,(1,[0, 1, 2, 5, 6, 7, 8, 3, 4]))]),
  (475,[
    (512,(2,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (477,[
    (512,(2,[0, 2, 1, 3, 4, 7, 8, 5, 6]))]),
  (478,[
    (512,(2,[2, 0, 1, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(0,[0, 1, 2, 7, 8, 3, 4, 5, 6]))]),
  (499,[
    (512,(2,[0, 1, 2, 7, 8, 3, 4, 5, 6]))]),
  (501,[
    (512,(2,[0, 2, 1, 7, 8, 3, 4, 5, 6]))]),
  (502,[
    (512,(2,[2, 0, 1, 7, 8, 3, 4, 5, 6]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases133 : Array (NineOuterCase nineOuterRepairShape133) := #[nineOuterRepairCase133_0, nineOuterRepairCase133_1, nineOuterRepairCase133_2, nineOuterRepairCase133_3]

def nineOuterRepairBoard133 : NineOuterBoard where
  s := nineOuterRepairShape133
  cases := nineOuterRepairCases133
  routes := nineOuterRepairRoutes133
  checked := by decide +kernel

#print axioms nineOuterRepairBoard133
end UnionClosedBoundary.FiniteMask
