import CardinalityNineOuterRepair20Data
import CardinalityNineOuterRepair20C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes20 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases20 : Array (NineOuterCase nineOuterRepairShape20) := #[nineOuterRepairCase20_0, nineOuterRepairCase20_1, nineOuterRepairCase20_2]

def nineOuterRepairBoard20 : NineOuterBoard where
  s := nineOuterRepairShape20
  cases := nineOuterRepairCases20
  routes := nineOuterRepairRoutes20
  checked := by decide +kernel

#print axioms nineOuterRepairBoard20
end UnionClosedBoundary.FiniteMask
