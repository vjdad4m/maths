import CardinalityNineOuterRepair22Data
import CardinalityNineOuterRepair22C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes22 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (493,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases22 : Array (NineOuterCase nineOuterRepairShape22) := #[nineOuterRepairCase22_0, nineOuterRepairCase22_1, nineOuterRepairCase22_2]

def nineOuterRepairBoard22 : NineOuterBoard where
  s := nineOuterRepairShape22
  cases := nineOuterRepairCases22
  routes := nineOuterRepairRoutes22
  checked := by decide +kernel

#print axioms nineOuterRepairBoard22
end UnionClosedBoundary.FiniteMask
