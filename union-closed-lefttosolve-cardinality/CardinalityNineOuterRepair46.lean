import CardinalityNineOuterRepair46Data
import CardinalityNineOuterRepair46C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes46 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (443,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (475,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 6, 4, 5, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 6, 3, 4, 5, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases46 : Array (NineOuterCase nineOuterRepairShape46) := #[nineOuterRepairCase46_0, nineOuterRepairCase46_1, nineOuterRepairCase46_2, nineOuterRepairCase46_3]

def nineOuterRepairBoard46 : NineOuterBoard where
  s := nineOuterRepairShape46
  cases := nineOuterRepairCases46
  routes := nineOuterRepairRoutes46
  checked := by decide +kernel

#print axioms nineOuterRepairBoard46
end UnionClosedBoundary.FiniteMask
