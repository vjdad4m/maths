import CardinalityNineOuterRepair93Data
import CardinalityNineOuterRepair93C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes93 : NineOuterRoutes := [
  (505,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(0,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(0,[1, 2, 0, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases93 : Array (NineOuterCase nineOuterRepairShape93) := #[nineOuterRepairCase93_0]

def nineOuterRepairBoard93 : NineOuterBoard where
  s := nineOuterRepairShape93
  cases := nineOuterRepairCases93
  routes := nineOuterRepairRoutes93
  checked := by decide +kernel

#print axioms nineOuterRepairBoard93
end UnionClosedBoundary.FiniteMask
