import CardinalityNineOuterRepair97Data
import CardinalityNineOuterRepair97C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes97 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (471,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(2,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (478,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 5, 6, 3, 4, 7, 8]))]),
  (501,[
    (512,(2,[0, 3, 4, 5, 6, 1, 2, 7, 8]))]),
  (502,[
    (512,(3,[0, 1, 2, 5, 6, 3, 4, 7, 8]))]),
  (505,[
    (512,(1,[0, 5, 6, 1, 2, 3, 4, 7, 8]))]),
  (508,[
    (512,(3,[0, 5, 6, 1, 2, 3, 4, 7, 8]))])]
private def nineOuterRepairCases97 : Array (NineOuterCase nineOuterRepairShape97) := #[nineOuterRepairCase97_0, nineOuterRepairCase97_1, nineOuterRepairCase97_2, nineOuterRepairCase97_3]

def nineOuterRepairBoard97 : NineOuterBoard where
  s := nineOuterRepairShape97
  cases := nineOuterRepairCases97
  routes := nineOuterRepairRoutes97
  checked := by decide +kernel

#print axioms nineOuterRepairBoard97
end UnionClosedBoundary.FiniteMask
