import CardinalityNineOuterRepair63Data
import CardinalityNineOuterRepair63C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes63 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases63 : Array (NineOuterCase nineOuterRepairShape63) := #[nineOuterRepairCase63_0, nineOuterRepairCase63_1, nineOuterRepairCase63_2, nineOuterRepairCase63_3]

def nineOuterRepairBoard63 : NineOuterBoard where
  s := nineOuterRepairShape63
  cases := nineOuterRepairCases63
  routes := nineOuterRepairRoutes63
  checked := by decide +kernel

#print axioms nineOuterRepairBoard63
end UnionClosedBoundary.FiniteMask
