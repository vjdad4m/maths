import CardinalityNineOuterRepair32Data
import CardinalityNineOuterRepair32C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes32 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases32 : Array (NineOuterCase nineOuterRepairShape32) := #[nineOuterRepairCase32_0, nineOuterRepairCase32_1, nineOuterRepairCase32_2]

def nineOuterRepairBoard32 : NineOuterBoard where
  s := nineOuterRepairShape32
  cases := nineOuterRepairCases32
  routes := nineOuterRepairRoutes32
  checked := by decide +kernel

#print axioms nineOuterRepairBoard32
end UnionClosedBoundary.FiniteMask
