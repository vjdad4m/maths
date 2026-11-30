import CardinalityNineOuterRepair119Data
import CardinalityNineOuterRepair119C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes119 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (415,[
    (512,(0,[0, 1, 2, 3, 4, 7, 8, 5, 6]))]),
  (487,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(1,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(1,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(1,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 3, 4, 2, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 3, 1, 4, 2, 5, 6, 7, 8]))]),
  (502,[
    (512,(1,[3, 0, 1, 4, 2, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[3, 0, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[3, 4, 0, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases119 : Array (NineOuterCase nineOuterRepairShape119) := #[nineOuterRepairCase119_0, nineOuterRepairCase119_1]

def nineOuterRepairBoard119 : NineOuterBoard where
  s := nineOuterRepairShape119
  cases := nineOuterRepairCases119
  routes := nineOuterRepairRoutes119
  checked := by decide +kernel

#print axioms nineOuterRepairBoard119
end UnionClosedBoundary.FiniteMask
