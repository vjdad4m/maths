import CardinalityNineOuterRepair116Data
import CardinalityNineOuterRepair116C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes116 : NineOuterRoutes := [
  (499,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(0,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(0,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 2, 3, 1, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(0,[2, 0, 3, 1, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases116 : Array (NineOuterCase nineOuterRepairShape116) := #[nineOuterRepairCase116_0]

def nineOuterRepairBoard116 : NineOuterBoard where
  s := nineOuterRepairShape116
  cases := nineOuterRepairCases116
  routes := nineOuterRepairRoutes116
  checked := by decide +kernel

#print axioms nineOuterRepairBoard116
end UnionClosedBoundary.FiniteMask
