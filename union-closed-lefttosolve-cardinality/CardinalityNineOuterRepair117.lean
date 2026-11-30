import CardinalityNineOuterRepair117Data
import CardinalityNineOuterRepair117C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes117 : NineOuterRoutes := [
  (239,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (367,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 8, 5, 6, 7]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(4,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases117 : Array (NineOuterCase nineOuterRepairShape117) := #[nineOuterRepairCase117_0, nineOuterRepairCase117_1, nineOuterRepairCase117_2, nineOuterRepairCase117_3, nineOuterRepairCase117_4, nineOuterRepairCase117_5]

def nineOuterRepairBoard117 : NineOuterBoard where
  s := nineOuterRepairShape117
  cases := nineOuterRepairCases117
  routes := nineOuterRepairRoutes117
  checked := by decide +kernel

#print axioms nineOuterRepairBoard117
end UnionClosedBoundary.FiniteMask
