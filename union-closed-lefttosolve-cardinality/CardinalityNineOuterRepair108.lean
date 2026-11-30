import CardinalityNineOuterRepair108Data
import CardinalityNineOuterRepair108C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes108 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(1,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(1,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases108 : Array (NineOuterCase nineOuterRepairShape108) := #[nineOuterRepairCase108_0, nineOuterRepairCase108_1, nineOuterRepairCase108_2]

def nineOuterRepairBoard108 : NineOuterBoard where
  s := nineOuterRepairShape108
  cases := nineOuterRepairCases108
  routes := nineOuterRepairRoutes108
  checked := by decide +kernel

#print axioms nineOuterRepairBoard108
end UnionClosedBoundary.FiniteMask
