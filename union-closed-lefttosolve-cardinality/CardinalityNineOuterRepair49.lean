import CardinalityNineOuterRepair49Data
import CardinalityNineOuterRepair49C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes49 : NineOuterRoutes := [
  (505,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases49 : Array (NineOuterCase nineOuterRepairShape49) := #[nineOuterRepairCase49_0, nineOuterRepairCase49_1]

def nineOuterRepairBoard49 : NineOuterBoard where
  s := nineOuterRepairShape49
  cases := nineOuterRepairCases49
  routes := nineOuterRepairRoutes49
  checked := by decide +kernel

#print axioms nineOuterRepairBoard49
end UnionClosedBoundary.FiniteMask
