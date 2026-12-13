import Transfer

namespace Erdos64.Prefix.Split.Controls
private def a0 : State 8 := start 0
private def a1 := a0.grow 1 {0}
private def a2 := a1.grow 2 {0}
private def a3 := a2.grow 3 {1}
private def a4 := a3.retire 1
private def a5 := a4.grow 4 {2}
private def a8 := a5.grow 5 {2,4}
private def left := a8.grow 6 {3,4}
private def right := a8.grow 6 {3,5}
private def swap45 : List (Fin 8) := [0,1,2,3,5,4,6]

-- The endpoints need distinct new neighbours but only one label is left.
example : left.conflict {3,6} [⟨3,1,0,2,5,4,6⟩] = true := by decide +kernel
example : left.conflict {3,6} [] = false := by decide +kernel
example : left.conflict {3,6} [⟨3,1,0,2,4,4,6⟩] = false := by decide +kernel
example : left.conflict {3} [] = false := by decide +kernel

-- Missing labels default to fixed points, so the empty permutation is identity.
example : right.renameOK left swap45 swap45 = true := by decide +kernel
example : right.renameOK left swap45 [] = false := by decide +kernel
example : right.renameOK left [] [] = false := by decide +kernel
example : right.renameOK left [0,1,2,3,5,5,6] swap45 = false := by decide +kernel

private theorem close_left : left.closed := left.clique {3,6} [⟨3,1,0,2,5,4,6⟩] (by decide +kernel)
theorem close_right : right.closed :=
  right.transfer left swap45 swap45 (by decide +kernel) close_left
#print axioms close_right
end Erdos64.Prefix.Split.Controls
