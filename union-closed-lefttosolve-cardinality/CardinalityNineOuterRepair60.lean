import CardinalityNineOuterRepair60Data
import CardinalityNineOuterRepair60C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes60 : NineOuterRoutes := [
  (505,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(0,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases60 : Array (NineOuterCase nineOuterRepairShape60) := #[nineOuterRepairCase60_0]

def nineOuterRepairBoard60 : NineOuterBoard where
  s := nineOuterRepairShape60
  cases := nineOuterRepairCases60
  routes := nineOuterRepairRoutes60
  checked := by decide +kernel

#print axioms nineOuterRepairBoard60
end UnionClosedBoundary.FiniteMask
