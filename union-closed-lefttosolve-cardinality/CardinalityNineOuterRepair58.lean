import CardinalityNineOuterRepair58Data
import CardinalityNineOuterRepair58C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes58 : NineOuterRoutes := [
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(0,[0, 1, 2, 6, 7, 8, 3, 4, 5]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(1,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(1,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases58 : Array (NineOuterCase nineOuterRepairShape58) := #[nineOuterRepairCase58_0, nineOuterRepairCase58_1]

def nineOuterRepairBoard58 : NineOuterBoard where
  s := nineOuterRepairShape58
  cases := nineOuterRepairCases58
  routes := nineOuterRepairRoutes58
  checked := by decide +kernel

#print axioms nineOuterRepairBoard58
end UnionClosedBoundary.FiniteMask
