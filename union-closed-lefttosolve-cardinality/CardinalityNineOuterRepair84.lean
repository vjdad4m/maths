import CardinalityNineOuterRepair84Data
import CardinalityNineOuterRepair84C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes84 : NineOuterRoutes := [
  (223,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (475,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (478,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (506,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases84 : Array (NineOuterCase nineOuterRepairShape84) := #[nineOuterRepairCase84_0, nineOuterRepairCase84_1, nineOuterRepairCase84_2, nineOuterRepairCase84_3, nineOuterRepairCase84_4, nineOuterRepairCase84_5]

def nineOuterRepairBoard84 : NineOuterBoard where
  s := nineOuterRepairShape84
  cases := nineOuterRepairCases84
  routes := nineOuterRepairRoutes84
  checked := by decide +kernel

#print axioms nineOuterRepairBoard84
end UnionClosedBoundary.FiniteMask
