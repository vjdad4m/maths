import CardinalityNineOuterRepair68Data
import CardinalityNineOuterRepair68C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes68 : NineOuterRoutes := [
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(1,[2, 3, 0, 1, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 4, 5, 2, 3, 6, 7, 8]))]),
  (506,[
    (512,(1,[2, 3, 4, 5, 0, 1, 6, 7, 8]))]),
  (508,[
    (512,(0,[4, 5, 0, 1, 2, 3, 6, 7, 8]))])]
private def nineOuterRepairCases68 : Array (NineOuterCase nineOuterRepairShape68) := #[nineOuterRepairCase68_0, nineOuterRepairCase68_1]

def nineOuterRepairBoard68 : NineOuterBoard where
  s := nineOuterRepairShape68
  cases := nineOuterRepairCases68
  routes := nineOuterRepairRoutes68
  checked := by decide +kernel

#print axioms nineOuterRepairBoard68
end UnionClosedBoundary.FiniteMask
