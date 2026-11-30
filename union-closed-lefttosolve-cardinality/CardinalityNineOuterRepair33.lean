import CardinalityNineOuterRepair33Data
import CardinalityNineOuterRepair33C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes33 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases33 : Array (NineOuterCase nineOuterRepairShape33) := #[nineOuterRepairCase33_0, nineOuterRepairCase33_1]

def nineOuterRepairBoard33 : NineOuterBoard where
  s := nineOuterRepairShape33
  cases := nineOuterRepairCases33
  routes := nineOuterRepairRoutes33
  checked := by decide +kernel

#print axioms nineOuterRepairBoard33
end UnionClosedBoundary.FiniteMask
