import CardinalityNineOuterRepair48Data
import CardinalityNineOuterRepair48C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes48 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases48 : Array (NineOuterCase nineOuterRepairShape48) := #[nineOuterRepairCase48_0, nineOuterRepairCase48_1, nineOuterRepairCase48_2]

def nineOuterRepairBoard48 : NineOuterBoard where
  s := nineOuterRepairShape48
  cases := nineOuterRepairCases48
  routes := nineOuterRepairRoutes48
  checked := by decide +kernel

#print axioms nineOuterRepairBoard48
end UnionClosedBoundary.FiniteMask
