import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_2 : List ℤ := [-24, -37, -38, -37, -42, -33, -37, -17, -37, -39, -35, -17, -36, -17, -16, -3, -37, -36, -36, -18, -33, -16, -18, -3, -37, -17, -17, -3, -18, -3, -3, 0]
private theorem lpChunk0_2_0 : lpChunkValue lpShape0 lpCombo0_2 0 = (-24:ℤ) := by decide +kernel
private theorem lpChunk0_2_1 : lpChunkValue lpShape0 lpCombo0_2 1 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_2_2 : lpChunkValue lpShape0 lpCombo0_2 2 = (-38:ℤ) := by decide +kernel
private theorem lpChunk0_2_3 : lpChunkValue lpShape0 lpCombo0_2 3 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_2_4 : lpChunkValue lpShape0 lpCombo0_2 4 = (-42:ℤ) := by decide +kernel
private theorem lpChunk0_2_5 : lpChunkValue lpShape0 lpCombo0_2 5 = (-33:ℤ) := by decide +kernel
private theorem lpChunk0_2_6 : lpChunkValue lpShape0 lpCombo0_2 6 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_2_7 : lpChunkValue lpShape0 lpCombo0_2 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_2_8 : lpChunkValue lpShape0 lpCombo0_2 8 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_2_9 : lpChunkValue lpShape0 lpCombo0_2 9 = (-39:ℤ) := by decide +kernel
private theorem lpChunk0_2_10 : lpChunkValue lpShape0 lpCombo0_2 10 = (-35:ℤ) := by decide +kernel
private theorem lpChunk0_2_11 : lpChunkValue lpShape0 lpCombo0_2 11 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_2_12 : lpChunkValue lpShape0 lpCombo0_2 12 = (-36:ℤ) := by decide +kernel
private theorem lpChunk0_2_13 : lpChunkValue lpShape0 lpCombo0_2 13 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_2_14 : lpChunkValue lpShape0 lpCombo0_2 14 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_2_15 : lpChunkValue lpShape0 lpCombo0_2 15 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_2_16 : lpChunkValue lpShape0 lpCombo0_2 16 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_2_17 : lpChunkValue lpShape0 lpCombo0_2 17 = (-36:ℤ) := by decide +kernel
private theorem lpChunk0_2_18 : lpChunkValue lpShape0 lpCombo0_2 18 = (-36:ℤ) := by decide +kernel
private theorem lpChunk0_2_19 : lpChunkValue lpShape0 lpCombo0_2 19 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_2_20 : lpChunkValue lpShape0 lpCombo0_2 20 = (-33:ℤ) := by decide +kernel
private theorem lpChunk0_2_21 : lpChunkValue lpShape0 lpCombo0_2 21 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_2_22 : lpChunkValue lpShape0 lpCombo0_2 22 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_2_23 : lpChunkValue lpShape0 lpCombo0_2 23 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_2_24 : lpChunkValue lpShape0 lpCombo0_2 24 = (-37:ℤ) := by decide +kernel
private theorem lpChunk0_2_25 : lpChunkValue lpShape0 lpCombo0_2 25 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_2_26 : lpChunkValue lpShape0 lpCombo0_2 26 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_2_27 : lpChunkValue lpShape0 lpCombo0_2 27 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_2_28 : lpChunkValue lpShape0 lpCombo0_2 28 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_2_29 : lpChunkValue lpShape0 lpCombo0_2 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_2_30 : lpChunkValue lpShape0 lpCombo0_2 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_2_31 : lpChunkValue lpShape0 lpCombo0_2 31 = (0:ℤ) := by decide +kernel
private theorem lpAll0_2 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_2 j.val = lpChunkClaim0_2[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_2_0
  · exact lpChunk0_2_1
  · exact lpChunk0_2_2
  · exact lpChunk0_2_3
  · exact lpChunk0_2_4
  · exact lpChunk0_2_5
  · exact lpChunk0_2_6
  · exact lpChunk0_2_7
  · exact lpChunk0_2_8
  · exact lpChunk0_2_9
  · exact lpChunk0_2_10
  · exact lpChunk0_2_11
  · exact lpChunk0_2_12
  · exact lpChunk0_2_13
  · exact lpChunk0_2_14
  · exact lpChunk0_2_15
  · exact lpChunk0_2_16
  · exact lpChunk0_2_17
  · exact lpChunk0_2_18
  · exact lpChunk0_2_19
  · exact lpChunk0_2_20
  · exact lpChunk0_2_21
  · exact lpChunk0_2_22
  · exact lpChunk0_2_23
  · exact lpChunk0_2_24
  · exact lpChunk0_2_25
  · exact lpChunk0_2_26
  · exact lpChunk0_2_27
  · exact lpChunk0_2_28
  · exact lpChunk0_2_29
  · exact lpChunk0_2_30
  · exact lpChunk0_2_31
def lpNode0_2 : ShapeUnsat lpShape0 1 lpAssume0_2 := .leaf lpCombo0_2
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_2 lpCombo0_2 (fun j => lpChunkClaim0_2[j]!)
    (by decide +kernel) lpAll0_2 (by decide +kernel))

#print axioms lpNode0_2

end UnionClosedBoundary.NineMask
