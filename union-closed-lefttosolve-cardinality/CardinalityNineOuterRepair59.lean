import CardinalityNineOuterRepair59Data
import CardinalityNineOuterRepair59C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes59 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases59 : Array (NineOuterCase nineOuterRepairShape59) := #[nineOuterRepairCase59_0, nineOuterRepairCase59_1]

def nineOuterRepairBoard59 : NineOuterBoard where
  s := nineOuterRepairShape59
  cases := nineOuterRepairCases59
  routes := nineOuterRepairRoutes59
  checked := by decide +kernel

#print axioms nineOuterRepairBoard59
end UnionClosedBoundary.FiniteMask
