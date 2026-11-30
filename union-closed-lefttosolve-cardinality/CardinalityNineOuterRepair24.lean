import CardinalityNineOuterRepair24Data
import CardinalityNineOuterRepair24C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes24 : NineOuterRoutes := [
  (493,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 1, 4, 2, 3, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases24 : Array (NineOuterCase nineOuterRepairShape24) := #[nineOuterRepairCase24_0, nineOuterRepairCase24_1]

def nineOuterRepairBoard24 : NineOuterBoard where
  s := nineOuterRepairShape24
  cases := nineOuterRepairCases24
  routes := nineOuterRepairRoutes24
  checked := by decide +kernel

#print axioms nineOuterRepairBoard24
end UnionClosedBoundary.FiniteMask
