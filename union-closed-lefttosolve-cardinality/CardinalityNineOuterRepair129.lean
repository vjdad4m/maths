import CardinalityNineOuterRepair129Data
import CardinalityNineOuterRepair129C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes129 : NineOuterRoutes := [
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
private def nineOuterRepairCases129 : Array (NineOuterCase nineOuterRepairShape129) := #[nineOuterRepairCase129_0]

def nineOuterRepairBoard129 : NineOuterBoard where
  s := nineOuterRepairShape129
  cases := nineOuterRepairCases129
  routes := nineOuterRepairRoutes129
  checked := by decide +kernel

#print axioms nineOuterRepairBoard129
end UnionClosedBoundary.FiniteMask
