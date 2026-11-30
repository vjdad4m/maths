import CardinalityNineOuterRepair13Data
import CardinalityNineOuterRepair13C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes13 : NineOuterRoutes := [
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases13 : Array (NineOuterCase nineOuterRepairShape13) := #[nineOuterRepairCase13_0, nineOuterRepairCase13_1, nineOuterRepairCase13_2]

def nineOuterRepairBoard13 : NineOuterBoard where
  s := nineOuterRepairShape13
  cases := nineOuterRepairCases13
  routes := nineOuterRepairRoutes13
  checked := by decide +kernel

#print axioms nineOuterRepairBoard13
end UnionClosedBoundary.FiniteMask
