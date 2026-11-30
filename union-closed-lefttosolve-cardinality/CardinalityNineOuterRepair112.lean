import CardinalityNineOuterRepair112Data
import CardinalityNineOuterRepair112C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes112 : NineOuterRoutes := [
  (223,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (471,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (477,[
    (512,(1,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (478,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(3,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[0, 3, 4, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases112 : Array (NineOuterCase nineOuterRepairShape112) := #[nineOuterRepairCase112_0, nineOuterRepairCase112_1, nineOuterRepairCase112_2, nineOuterRepairCase112_3, nineOuterRepairCase112_4, nineOuterRepairCase112_5]

def nineOuterRepairBoard112 : NineOuterBoard where
  s := nineOuterRepairShape112
  cases := nineOuterRepairCases112
  routes := nineOuterRepairRoutes112
  checked := by decide +kernel

#print axioms nineOuterRepairBoard112
end UnionClosedBoundary.FiniteMask
