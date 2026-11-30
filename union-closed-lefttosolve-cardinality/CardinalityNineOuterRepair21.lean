import CardinalityNineOuterRepair21Data
import CardinalityNineOuterRepair21C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes21 : NineOuterRoutes := [
  (487,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases21 : Array (NineOuterCase nineOuterRepairShape21) := #[nineOuterRepairCase21_0, nineOuterRepairCase21_1, nineOuterRepairCase21_2]

def nineOuterRepairBoard21 : NineOuterBoard where
  s := nineOuterRepairShape21
  cases := nineOuterRepairCases21
  routes := nineOuterRepairRoutes21
  checked := by decide +kernel

#print axioms nineOuterRepairBoard21
end UnionClosedBoundary.FiniteMask
