import CardinalityNineOuterRepair54Data
import CardinalityNineOuterRepair54C0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairRoutes54 : NineOuterRoutes := [
  (251,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (379,[
    (512,(0,[0, 1, 2, 3, 4, 5, 6, 8, 7]))]),
  (443,[
    (512,(0,[0, 1, 2, 3, 4, 5, 8, 6, 7]))]),
  (475,[
    (512,(0,[0, 1, 2, 3, 4, 8, 5, 6, 7]))]),
  (491,[
    (512,(0,[0, 1, 2, 3, 8, 4, 5, 6, 7]))]),
  (499,[
    (512,(0,[0, 1, 2, 8, 3, 4, 5, 6, 7]))]),
  (506,[
    (512,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8]))]),
  (508,[
    (123,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8])),
    (187,(2,[0, 1, 2, 3, 4, 5, 7, 6, 8])),
    (219,(2,[0, 1, 2, 3, 4, 7, 5, 6, 8])),
    (235,(2,[0, 1, 2, 3, 7, 4, 5, 6, 8])),
    (243,(2,[0, 1, 2, 7, 3, 4, 5, 6, 8])),
    (250,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8])),
    (315,(2,[0, 1, 2, 3, 4, 5, 7, 8, 6])),
    (347,(2,[0, 1, 2, 3, 4, 7, 5, 8, 6])),
    (363,(2,[0, 1, 2, 3, 7, 4, 5, 8, 6])),
    (371,(2,[0, 1, 2, 7, 3, 4, 5, 8, 6])),
    (378,(3,[0, 1, 2, 3, 4, 5, 6, 8, 7])),
    (411,(2,[0, 1, 2, 3, 4, 7, 8, 5, 6])),
    (427,(2,[0, 1, 2, 3, 7, 4, 8, 5, 6])),
    (435,(2,[0, 1, 2, 7, 3, 4, 8, 5, 6])),
    (442,(3,[0, 1, 2, 3, 4, 5, 8, 6, 7])),
    (459,(2,[0, 1, 2, 3, 7, 8, 4, 5, 6])),
    (467,(2,[0, 1, 2, 7, 3, 8, 4, 5, 6])),
    (474,(3,[0, 1, 2, 3, 4, 8, 5, 6, 7])),
    (483,(2,[0, 1, 2, 7, 8, 3, 4, 5, 6])),
    (490,(3,[0, 1, 2, 3, 8, 4, 5, 6, 7])),
    (498,(3,[0, 1, 2, 8, 3, 4, 5, 6, 7]))])]
private def nineOuterRepairCases54 : Array (NineOuterCase nineOuterRepairShape54) := #[nineOuterRepairCase54_0, nineOuterRepairCase54_1, nineOuterRepairCase54_2, nineOuterRepairCase54_3]

def nineOuterRepairBoard54 : NineOuterBoard where
  s := nineOuterRepairShape54
  cases := nineOuterRepairCases54
  routes := nineOuterRepairRoutes54
  checked := by decide +kernel

#print axioms nineOuterRepairBoard54
end UnionClosedBoundary.FiniteMask
