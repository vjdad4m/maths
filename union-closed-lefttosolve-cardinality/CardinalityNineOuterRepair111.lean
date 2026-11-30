import CardinalityNineOuterRepair111Data
import CardinalityNineOuterRepair111C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes111 : NineOuterRoutes := [
  (223,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (475,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (478,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(4,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases111 : Array (NineOuterCase nineOuterRepairShape111) := #[nineOuterRepairCase111_0, nineOuterRepairCase111_1, nineOuterRepairCase111_2, nineOuterRepairCase111_3, nineOuterRepairCase111_4, nineOuterRepairCase111_5]

def nineOuterRepairBoard111 : NineOuterBoard where
  s := nineOuterRepairShape111
  cases := nineOuterRepairCases111
  routes := nineOuterRepairRoutes111
  checked := by decide +kernel

#print axioms nineOuterRepairBoard111
end UnionClosedBoundary.FiniteMask
