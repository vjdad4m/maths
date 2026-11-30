import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_11 : List ℤ := [-17, -16, -11, -8, -39, -49, -21, -9, -29, -23, -14, -4, -48, -24, -16, -2, -28, -22, -12, -4, -47, -24, -17, -2, -37, -18, -9, -2, -49, -18, -11, -1]
private theorem lpChunk0_11_0 : lpChunkValue lpShape0 lpCombo0_11 0 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_11_1 : lpChunkValue lpShape0 lpCombo0_11 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_11_2 : lpChunkValue lpShape0 lpCombo0_11 2 = (-11:ℤ) := by decide +kernel
private theorem lpChunk0_11_3 : lpChunkValue lpShape0 lpCombo0_11 3 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_11_4 : lpChunkValue lpShape0 lpCombo0_11 4 = (-39:ℤ) := by decide +kernel
private theorem lpChunk0_11_5 : lpChunkValue lpShape0 lpCombo0_11 5 = (-49:ℤ) := by decide +kernel
private theorem lpChunk0_11_6 : lpChunkValue lpShape0 lpCombo0_11 6 = (-21:ℤ) := by decide +kernel
private theorem lpChunk0_11_7 : lpChunkValue lpShape0 lpCombo0_11 7 = (-9:ℤ) := by decide +kernel
private theorem lpChunk0_11_8 : lpChunkValue lpShape0 lpCombo0_11 8 = (-29:ℤ) := by decide +kernel
private theorem lpChunk0_11_9 : lpChunkValue lpShape0 lpCombo0_11 9 = (-23:ℤ) := by decide +kernel
private theorem lpChunk0_11_10 : lpChunkValue lpShape0 lpCombo0_11 10 = (-14:ℤ) := by decide +kernel
private theorem lpChunk0_11_11 : lpChunkValue lpShape0 lpCombo0_11 11 = (-4:ℤ) := by decide +kernel
private theorem lpChunk0_11_12 : lpChunkValue lpShape0 lpCombo0_11 12 = (-48:ℤ) := by decide +kernel
private theorem lpChunk0_11_13 : lpChunkValue lpShape0 lpCombo0_11 13 = (-24:ℤ) := by decide +kernel
private theorem lpChunk0_11_14 : lpChunkValue lpShape0 lpCombo0_11 14 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_11_15 : lpChunkValue lpShape0 lpCombo0_11 15 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_11_16 : lpChunkValue lpShape0 lpCombo0_11 16 = (-28:ℤ) := by decide +kernel
private theorem lpChunk0_11_17 : lpChunkValue lpShape0 lpCombo0_11 17 = (-22:ℤ) := by decide +kernel
private theorem lpChunk0_11_18 : lpChunkValue lpShape0 lpCombo0_11 18 = (-12:ℤ) := by decide +kernel
private theorem lpChunk0_11_19 : lpChunkValue lpShape0 lpCombo0_11 19 = (-4:ℤ) := by decide +kernel
private theorem lpChunk0_11_20 : lpChunkValue lpShape0 lpCombo0_11 20 = (-47:ℤ) := by decide +kernel
private theorem lpChunk0_11_21 : lpChunkValue lpShape0 lpCombo0_11 21 = (-24:ℤ) := by decide +kernel
private theorem lpChunk0_11_22 : lpChunkValue lpShape0 lpCombo0_11 22 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_11_23 : lpChunkValue lpShape0 lpCombo0_11 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_11_24 : lpChunkValue lpShape0 lpCombo0_11 24 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_11_25 : lpChunkValue lpShape0 lpCombo0_11 25 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_11_26 : lpChunkValue lpShape0 lpCombo0_11 26 = (-9:ℤ) := by decide +kernel
private theorem lpChunk0_11_27 : lpChunkValue lpShape0 lpCombo0_11 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_11_28 : lpChunkValue lpShape0 lpCombo0_11 28 = (-49:ℤ) := by decide +kernel
private theorem lpChunk0_11_29 : lpChunkValue lpShape0 lpCombo0_11 29 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_11_30 : lpChunkValue lpShape0 lpCombo0_11 30 = (-11:ℤ) := by decide +kernel
private theorem lpChunk0_11_31 : lpChunkValue lpShape0 lpCombo0_11 31 = (-1:ℤ) := by decide +kernel
private theorem lpAll0_11 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_11 j.val = lpChunkClaim0_11[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_11_0
  · exact lpChunk0_11_1
  · exact lpChunk0_11_2
  · exact lpChunk0_11_3
  · exact lpChunk0_11_4
  · exact lpChunk0_11_5
  · exact lpChunk0_11_6
  · exact lpChunk0_11_7
  · exact lpChunk0_11_8
  · exact lpChunk0_11_9
  · exact lpChunk0_11_10
  · exact lpChunk0_11_11
  · exact lpChunk0_11_12
  · exact lpChunk0_11_13
  · exact lpChunk0_11_14
  · exact lpChunk0_11_15
  · exact lpChunk0_11_16
  · exact lpChunk0_11_17
  · exact lpChunk0_11_18
  · exact lpChunk0_11_19
  · exact lpChunk0_11_20
  · exact lpChunk0_11_21
  · exact lpChunk0_11_22
  · exact lpChunk0_11_23
  · exact lpChunk0_11_24
  · exact lpChunk0_11_25
  · exact lpChunk0_11_26
  · exact lpChunk0_11_27
  · exact lpChunk0_11_28
  · exact lpChunk0_11_29
  · exact lpChunk0_11_30
  · exact lpChunk0_11_31
def lpNode0_11 : ShapeUnsat lpShape0 1 lpAssume0_11 := .leaf lpCombo0_11
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_11 lpCombo0_11 (fun j => lpChunkClaim0_11[j]!)
    (by decide +kernel) lpAll0_11 (by decide +kernel))

#print axioms lpNode0_11

end UnionClosedBoundary.NineMask
