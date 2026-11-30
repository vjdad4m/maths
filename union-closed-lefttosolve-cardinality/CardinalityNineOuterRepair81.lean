import CardinalityNineOuterRepair81Data
import CardinalityNineOuterRepair81C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes81 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 3, 4, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases81 : Array (NineOuterCase nineOuterRepairShape81) := #[nineOuterRepairCase81_0, nineOuterRepairCase81_1, nineOuterRepairCase81_2]

def nineOuterRepairBoard81 : NineOuterBoard where
  s := nineOuterRepairShape81
  cases := nineOuterRepairCases81
  routes := nineOuterRepairRoutes81
  checked := by decide +kernel

#print axioms nineOuterRepairBoard81
end UnionClosedBoundary.FiniteMask
