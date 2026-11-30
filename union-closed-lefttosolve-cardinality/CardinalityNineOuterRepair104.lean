import CardinalityNineOuterRepair104Data
import CardinalityNineOuterRepair104C0
import CardinalityNineOuterRepair104C1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes104 : NineOuterRoutes := [
  (127,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (431,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(1,[0, 1, 2, 3, 4, 6, 5, 7, 8]))]),
  (491,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(3,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(5,[1, 0, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(6,[0, 1, 2, 3, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases104 : Array (NineOuterCase nineOuterRepairShape104) := #[nineOuterRepairCase104_0, nineOuterRepairCase104_1, nineOuterRepairCase104_2, nineOuterRepairCase104_3, nineOuterRepairCase104_4, nineOuterRepairCase104_5, nineOuterRepairCase104_6]

def nineOuterRepairBoard104 : NineOuterBoard where
  s := nineOuterRepairShape104
  cases := nineOuterRepairCases104
  routes := nineOuterRepairRoutes104
  checked := by decide +kernel

#print axioms nineOuterRepairBoard104
end UnionClosedBoundary.FiniteMask
