import CardinalityNineOuterRepair114Data
import CardinalityNineOuterRepair114C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes114 : NineOuterRoutes := [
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
private def nineOuterRepairCases114 : Array (NineOuterCase nineOuterRepairShape114) := #[nineOuterRepairCase114_0]

def nineOuterRepairBoard114 : NineOuterBoard where
  s := nineOuterRepairShape114
  cases := nineOuterRepairCases114
  routes := nineOuterRepairRoutes114
  checked := by decide +kernel

#print axioms nineOuterRepairBoard114
end UnionClosedBoundary.FiniteMask
