import CardinalityNineOuterRepair83Data
import CardinalityNineOuterRepair83C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes83 : NineOuterRoutes := [
  (223,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (351,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (477,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (478,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(0,[0, 5, 6, 7, 8, 1, 2, 3, 4]))]),
  (501,[
    (512,(0,[0, 5, 6, 8, 7, 1, 2, 3, 4]))]),
  (505,[
    (512,(0,[0, 5, 8, 6, 7, 1, 2, 3, 4]))]),
  (508,[
    (512,(2,[0, 5, 6, 7, 8, 1, 2, 3, 4]))])]
private def nineOuterRepairCases83 : Array (NineOuterCase nineOuterRepairShape83) := #[nineOuterRepairCase83_0, nineOuterRepairCase83_1, nineOuterRepairCase83_2]

def nineOuterRepairBoard83 : NineOuterBoard where
  s := nineOuterRepairShape83
  cases := nineOuterRepairCases83
  routes := nineOuterRepairRoutes83
  checked := by decide +kernel

#print axioms nineOuterRepairBoard83
end UnionClosedBoundary.FiniteMask
