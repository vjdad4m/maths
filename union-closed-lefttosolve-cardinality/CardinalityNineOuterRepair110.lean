import CardinalityNineOuterRepair110Data
import CardinalityNineOuterRepair110C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes110 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (439,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 6, 4, 5, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(2,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases110 : Array (NineOuterCase nineOuterRepairShape110) := #[nineOuterRepairCase110_0, nineOuterRepairCase110_1, nineOuterRepairCase110_2, nineOuterRepairCase110_3]

def nineOuterRepairBoard110 : NineOuterBoard where
  s := nineOuterRepairShape110
  cases := nineOuterRepairCases110
  routes := nineOuterRepairRoutes110
  checked := by decide +kernel

#print axioms nineOuterRepairBoard110
end UnionClosedBoundary.FiniteMask
