import CardinalityNineOuterRepair139Data
import CardinalityNineOuterRepair139C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes139 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (367,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (375,[
    (512,(2,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (379,[
    (512,(2,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (381,[
    (512,(2,[0, 4, 1, 2, 3, 5, 6, 7, 8]))]),
  (382,[
    (512,(2,[4, 0, 1, 2, 3, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (463,[
    (512,(2,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (471,[
    (512,(2,[0, 1, 2, 4, 3, 7, 8, 5, 6]))]),
  (475,[
    (512,(2,[0, 1, 4, 2, 3, 7, 8, 5, 6]))]),
  (477,[
    (512,(2,[0, 4, 1, 2, 3, 7, 8, 5, 6]))]),
  (478,[
    (512,(2,[4, 0, 1, 2, 3, 7, 8, 5, 6]))]),
  (487,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(3,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(3,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(3,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 3, 4, 2, 5, 6, 7, 8]))]),
  (501,[
    (512,(3,[0, 3, 1, 4, 2, 5, 6, 7, 8]))]),
  (502,[
    (512,(3,[3, 0, 1, 4, 2, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[3, 0, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[3, 4, 0, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases139 : Array (NineOuterCase nineOuterRepairShape139) := #[nineOuterRepairCase139_0, nineOuterRepairCase139_1, nineOuterRepairCase139_2, nineOuterRepairCase139_3]

def nineOuterRepairBoard139 : NineOuterBoard where
  s := nineOuterRepairShape139
  cases := nineOuterRepairCases139
  routes := nineOuterRepairRoutes139
  checked := by decide +kernel

#print axioms nineOuterRepairBoard139
end UnionClosedBoundary.FiniteMask
