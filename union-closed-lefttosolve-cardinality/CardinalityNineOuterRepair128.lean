import CardinalityNineOuterRepair128Data
import CardinalityNineOuterRepair128C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes128 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(0,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(0,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(0,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(0,[0, 1, 3, 4, 2, 5, 6, 7, 8]))]),
  (501,[
    (512,(0,[0, 3, 1, 4, 2, 5, 6, 7, 8]))]),
  (502,[
    (512,(0,[3, 0, 1, 4, 2, 5, 6, 7, 8]))]),
  (505,[
    (512,(0,[0, 3, 4, 1, 2, 5, 6, 7, 8]))]),
  (506,[
    (512,(0,[3, 0, 4, 1, 2, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[3, 4, 0, 1, 2, 5, 6, 7, 8]))])]
private def nineOuterRepairCases128 : Array (NineOuterCase nineOuterRepairShape128) := #[nineOuterRepairCase128_0]

def nineOuterRepairBoard128 : NineOuterBoard where
  s := nineOuterRepairShape128
  cases := nineOuterRepairCases128
  routes := nineOuterRepairRoutes128
  checked := by decide +kernel

#print axioms nineOuterRepairBoard128
end UnionClosedBoundary.FiniteMask
