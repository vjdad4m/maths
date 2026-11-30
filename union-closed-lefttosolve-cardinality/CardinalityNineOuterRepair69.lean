import CardinalityNineOuterRepair69Data
import CardinalityNineOuterRepair69C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes69 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (431,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (491,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(2,[2, 3, 0, 1, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(3,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases69 : Array (NineOuterCase nineOuterRepairShape69) := #[nineOuterRepairCase69_0, nineOuterRepairCase69_1, nineOuterRepairCase69_2, nineOuterRepairCase69_3, nineOuterRepairCase69_4]

def nineOuterRepairBoard69 : NineOuterBoard where
  s := nineOuterRepairShape69
  cases := nineOuterRepairCases69
  routes := nineOuterRepairRoutes69
  checked := by decide +kernel

#print axioms nineOuterRepairBoard69
end UnionClosedBoundary.FiniteMask
