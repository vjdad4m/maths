import CardinalityNineOuterRepair4Data
import CardinalityNineOuterRepair4C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes4 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases4 : Array (NineOuterCase nineOuterRepairShape4) := #[nineOuterRepairCase4_0, nineOuterRepairCase4_1, nineOuterRepairCase4_2]

def nineOuterRepairBoard4 : NineOuterBoard where
  s := nineOuterRepairShape4
  cases := nineOuterRepairCases4
  routes := nineOuterRepairRoutes4
  checked := by decide +kernel

#print axioms nineOuterRepairBoard4
end UnionClosedBoundary.FiniteMask
