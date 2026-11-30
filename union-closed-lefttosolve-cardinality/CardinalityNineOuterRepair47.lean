import CardinalityNineOuterRepair47Data
import CardinalityNineOuterRepair47C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes47 : NineOuterRoutes := [
  (239,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (367,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (463,[
    (512,(0,[0, 1, 2, 3, 4, 8, 5, 6, 7]))]),
  (494,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(2,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(2,[0, 3, 1, 2, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases47 : Array (NineOuterCase nineOuterRepairShape47) := #[nineOuterRepairCase47_0, nineOuterRepairCase47_1, nineOuterRepairCase47_2]

def nineOuterRepairBoard47 : NineOuterBoard where
  s := nineOuterRepairShape47
  cases := nineOuterRepairCases47
  routes := nineOuterRepairRoutes47
  checked := by decide +kernel

#print axioms nineOuterRepairBoard47
end UnionClosedBoundary.FiniteMask
