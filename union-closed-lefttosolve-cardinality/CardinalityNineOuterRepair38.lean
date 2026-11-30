import CardinalityNineOuterRepair38Data
import CardinalityNineOuterRepair38C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes38 : NineOuterRoutes := [
  (501,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases38 : Array (NineOuterCase nineOuterRepairShape38) := #[nineOuterRepairCase38_0, nineOuterRepairCase38_1]

def nineOuterRepairBoard38 : NineOuterBoard where
  s := nineOuterRepairShape38
  cases := nineOuterRepairCases38
  routes := nineOuterRepairRoutes38
  checked := by decide +kernel

#print axioms nineOuterRepairBoard38
end UnionClosedBoundary.FiniteMask
