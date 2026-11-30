import CardinalityNineOuterRepair72Data
import CardinalityNineOuterRepair72C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes72 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases72 : Array (NineOuterCase nineOuterRepairShape72) := #[nineOuterRepairCase72_0, nineOuterRepairCase72_1]

def nineOuterRepairBoard72 : NineOuterBoard where
  s := nineOuterRepairShape72
  cases := nineOuterRepairCases72
  routes := nineOuterRepairRoutes72
  checked := by decide +kernel

#print axioms nineOuterRepairBoard72
end UnionClosedBoundary.FiniteMask
