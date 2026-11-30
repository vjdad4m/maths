import CardinalityNineOuterRepair36Data
import CardinalityNineOuterRepair36C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes36 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases36 : Array (NineOuterCase nineOuterRepairShape36) := #[nineOuterRepairCase36_0, nineOuterRepairCase36_1, nineOuterRepairCase36_2]

def nineOuterRepairBoard36 : NineOuterBoard where
  s := nineOuterRepairShape36
  cases := nineOuterRepairCases36
  routes := nineOuterRepairRoutes36
  checked := by decide +kernel

#print axioms nineOuterRepairBoard36
end UnionClosedBoundary.FiniteMask
