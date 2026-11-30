import CardinalityNineOuterRepair76Data
import CardinalityNineOuterRepair76C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes76 : NineOuterRoutes := [
  (491,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases76 : Array (NineOuterCase nineOuterRepairShape76) := #[nineOuterRepairCase76_0, nineOuterRepairCase76_1, nineOuterRepairCase76_2]

def nineOuterRepairBoard76 : NineOuterBoard where
  s := nineOuterRepairShape76
  cases := nineOuterRepairCases76
  routes := nineOuterRepairRoutes76
  checked := by decide +kernel

#print axioms nineOuterRepairBoard76
end UnionClosedBoundary.FiniteMask
