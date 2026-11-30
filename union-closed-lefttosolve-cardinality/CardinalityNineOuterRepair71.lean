import CardinalityNineOuterRepair71Data
import CardinalityNineOuterRepair71C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes71 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases71 : Array (NineOuterCase nineOuterRepairShape71) := #[nineOuterRepairCase71_0, nineOuterRepairCase71_1, nineOuterRepairCase71_2]

def nineOuterRepairBoard71 : NineOuterBoard where
  s := nineOuterRepairShape71
  cases := nineOuterRepairCases71
  routes := nineOuterRepairRoutes71
  checked := by decide +kernel

#print axioms nineOuterRepairBoard71
end UnionClosedBoundary.FiniteMask
