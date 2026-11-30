import CardinalityNineOuterRepair99Data
import CardinalityNineOuterRepair99C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes99 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(1,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 2, 3, 1, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[2, 0, 3, 1, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases99 : Array (NineOuterCase nineOuterRepairShape99) := #[nineOuterRepairCase99_0, nineOuterRepairCase99_1]

def nineOuterRepairBoard99 : NineOuterBoard where
  s := nineOuterRepairShape99
  cases := nineOuterRepairCases99
  routes := nineOuterRepairRoutes99
  checked := by decide +kernel

#print axioms nineOuterRepairBoard99
end UnionClosedBoundary.FiniteMask
