import CardinalityNineOuterRepair91Data
import CardinalityNineOuterRepair91C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes91 : NineOuterRoutes := [
  (239,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (367,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 8, 5, 6, 7]))]),
  (491,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(1,[2, 3, 0, 1, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases91 : Array (NineOuterCase nineOuterRepairShape91) := #[nineOuterRepairCase91_0, nineOuterRepairCase91_1, nineOuterRepairCase91_2, nineOuterRepairCase91_3]

def nineOuterRepairBoard91 : NineOuterBoard where
  s := nineOuterRepairShape91
  cases := nineOuterRepairCases91
  routes := nineOuterRepairRoutes91
  checked := by decide +kernel

#print axioms nineOuterRepairBoard91
end UnionClosedBoundary.FiniteMask
