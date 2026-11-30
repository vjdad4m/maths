import CardinalityNineOuterRepair121Data
import CardinalityNineOuterRepair121C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes121 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (375,[
    (512,(1,[0, 1, 2, 5, 6, 3, 4, 7, 8]))]),
  (381,[
    (512,(1,[0, 5, 6, 1, 2, 3, 4, 7, 8]))]),
  (382,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (471,[
    (512,(1,[0, 1, 2, 5, 6, 7, 8, 3, 4]))]),
  (477,[
    (512,(1,[0, 5, 6, 1, 2, 7, 8, 3, 4]))]),
  (478,[
    (512,(2,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(0,[0, 1, 2, 7, 8, 3, 4, 5, 6]))]),
  (501,[
    (512,(1,[0, 5, 6, 7, 8, 1, 2, 3, 4]))]),
  (502,[
    (512,(2,[0, 1, 2, 7, 8, 3, 4, 5, 6]))]),
  (505,[
    (512,(0,[0, 7, 8, 1, 2, 3, 4, 5, 6]))]),
  (508,[
    (512,(2,[0, 7, 8, 1, 2, 3, 4, 5, 6]))])]
private def nineOuterRepairCases121 : Array (NineOuterCase nineOuterRepairShape121) := #[nineOuterRepairCase121_0, nineOuterRepairCase121_1, nineOuterRepairCase121_2]

def nineOuterRepairBoard121 : NineOuterBoard where
  s := nineOuterRepairShape121
  cases := nineOuterRepairCases121
  routes := nineOuterRepairRoutes121
  checked := by decide +kernel

#print axioms nineOuterRepairBoard121
end UnionClosedBoundary.FiniteMask
