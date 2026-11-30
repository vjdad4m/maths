import CardinalityNineOuterRepair41Data
import CardinalityNineOuterRepair41C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes41 : NineOuterRoutes := [
  (477,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(0,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (501,[
    (512,(0,[0, 1, 2, 5, 3, 4, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 1, 5, 2, 3, 4, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases41 : Array (NineOuterCase nineOuterRepairShape41) := #[nineOuterRepairCase41_0, nineOuterRepairCase41_1]

def nineOuterRepairBoard41 : NineOuterBoard where
  s := nineOuterRepairShape41
  cases := nineOuterRepairCases41
  routes := nineOuterRepairRoutes41
  checked := by decide +kernel

#print axioms nineOuterRepairBoard41
end UnionClosedBoundary.FiniteMask
