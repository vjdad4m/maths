import CardinalityNineOuterRepair12Data
import CardinalityNineOuterRepair12C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes12 : NineOuterRoutes := [
  (471,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(0,[0, 1, 2, 3, 5, 4, 6, 7, 8]))]),
  (502,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(0,[3, 4, 5, 0, 1, 2, 6, 7, 8]))]),
  (508,[
    (512,(0,[3, 5, 4, 0, 1, 2, 6, 7, 8]))])]
private def nineOuterRepairCases12 : Array (NineOuterCase nineOuterRepairShape12) := #[nineOuterRepairCase12_0, nineOuterRepairCase12_1]

def nineOuterRepairBoard12 : NineOuterBoard where
  s := nineOuterRepairShape12
  cases := nineOuterRepairCases12
  routes := nineOuterRepairRoutes12
  checked := by decide +kernel

#print axioms nineOuterRepairBoard12
end UnionClosedBoundary.FiniteMask
