import CardinalityNineOuterRepair136Data
import CardinalityNineOuterRepair136C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes136 : NineOuterRoutes := [
  (191,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (319,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (431,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (439,[
    (512,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (443,[
    (512,(2,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (445,[
    (512,(2,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (446,[
    (512,(2,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (463,[
    (512,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (487,[
    (512,(4,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (491,[
    (512,(4,[0, 1, 3, 2, 4, 5, 6, 7, 8]))]),
  (493,[
    (512,(4,[0, 3, 1, 2, 4, 5, 6, 7, 8]))]),
  (494,[
    (512,(4,[3, 0, 1, 2, 4, 5, 6, 7, 8]))]),
  (499,[
    (512,(5,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (501,[
    (512,(5,[0, 2, 1, 3, 4, 5, 6, 7, 8]))]),
  (502,[
    (512,(5,[2, 0, 1, 3, 4, 5, 6, 7, 8]))]),
  (505,[
    (512,(5,[0, 2, 3, 1, 4, 5, 6, 7, 8]))]),
  (506,[
    (512,(5,[2, 0, 3, 1, 4, 5, 6, 7, 8]))]),
  (508,[
    (512,(5,[2, 3, 0, 1, 4, 5, 6, 7, 8]))])]
private def nineOuterRepairCases136 : Array (NineOuterCase nineOuterRepairShape136) := #[nineOuterRepairCase136_0, nineOuterRepairCase136_1, nineOuterRepairCase136_2, nineOuterRepairCase136_3, nineOuterRepairCase136_4, nineOuterRepairCase136_5]

def nineOuterRepairBoard136 : NineOuterBoard where
  s := nineOuterRepairShape136
  cases := nineOuterRepairCases136
  routes := nineOuterRepairRoutes136
  checked := by decide +kernel

#print axioms nineOuterRepairBoard136
end UnionClosedBoundary.FiniteMask
