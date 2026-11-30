import CardinalityNineOuterRepair80Data
import CardinalityNineOuterRepair80C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes80 : NineOuterRoutes := [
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
private def nineOuterRepairCases80 : Array (NineOuterCase nineOuterRepairShape80) := #[nineOuterRepairCase80_0, nineOuterRepairCase80_1, nineOuterRepairCase80_2]

def nineOuterRepairBoard80 : NineOuterBoard where
  s := nineOuterRepairShape80
  cases := nineOuterRepairCases80
  routes := nineOuterRepairRoutes80
  checked := by decide +kernel

#print axioms nineOuterRepairBoard80
end UnionClosedBoundary.FiniteMask
