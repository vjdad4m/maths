import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_6 : List ℤ := [0, 0, 0, -8, 0, -2, -2, -14, 0, -4, -3, -12, -6, -15, -21, -31, 0, -3, -2, -13, -5, -17, -17, -31, -5, -20, -16, -31, -30, -43, -39, -53]
private theorem lpChunk0_6_0 : lpChunkValue lpShape0 lpCombo0_6 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_6_1 : lpChunkValue lpShape0 lpCombo0_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_6_2 : lpChunkValue lpShape0 lpCombo0_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_6_3 : lpChunkValue lpShape0 lpCombo0_6 3 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_6_4 : lpChunkValue lpShape0 lpCombo0_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_6_5 : lpChunkValue lpShape0 lpCombo0_6 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_6_6 : lpChunkValue lpShape0 lpCombo0_6 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_6_7 : lpChunkValue lpShape0 lpCombo0_6 7 = (-14:ℤ) := by decide +kernel
private theorem lpChunk0_6_8 : lpChunkValue lpShape0 lpCombo0_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_6_9 : lpChunkValue lpShape0 lpCombo0_6 9 = (-4:ℤ) := by decide +kernel
private theorem lpChunk0_6_10 : lpChunkValue lpShape0 lpCombo0_6 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_6_11 : lpChunkValue lpShape0 lpCombo0_6 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk0_6_12 : lpChunkValue lpShape0 lpCombo0_6 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk0_6_13 : lpChunkValue lpShape0 lpCombo0_6 13 = (-15:ℤ) := by decide +kernel
private theorem lpChunk0_6_14 : lpChunkValue lpShape0 lpCombo0_6 14 = (-21:ℤ) := by decide +kernel
private theorem lpChunk0_6_15 : lpChunkValue lpShape0 lpCombo0_6 15 = (-31:ℤ) := by decide +kernel
private theorem lpChunk0_6_16 : lpChunkValue lpShape0 lpCombo0_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_6_17 : lpChunkValue lpShape0 lpCombo0_6 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_6_18 : lpChunkValue lpShape0 lpCombo0_6 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_6_19 : lpChunkValue lpShape0 lpCombo0_6 19 = (-13:ℤ) := by decide +kernel
private theorem lpChunk0_6_20 : lpChunkValue lpShape0 lpCombo0_6 20 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_6_21 : lpChunkValue lpShape0 lpCombo0_6 21 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_6_22 : lpChunkValue lpShape0 lpCombo0_6 22 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_6_23 : lpChunkValue lpShape0 lpCombo0_6 23 = (-31:ℤ) := by decide +kernel
private theorem lpChunk0_6_24 : lpChunkValue lpShape0 lpCombo0_6 24 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_6_25 : lpChunkValue lpShape0 lpCombo0_6 25 = (-20:ℤ) := by decide +kernel
private theorem lpChunk0_6_26 : lpChunkValue lpShape0 lpCombo0_6 26 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_6_27 : lpChunkValue lpShape0 lpCombo0_6 27 = (-31:ℤ) := by decide +kernel
private theorem lpChunk0_6_28 : lpChunkValue lpShape0 lpCombo0_6 28 = (-30:ℤ) := by decide +kernel
private theorem lpChunk0_6_29 : lpChunkValue lpShape0 lpCombo0_6 29 = (-43:ℤ) := by decide +kernel
private theorem lpChunk0_6_30 : lpChunkValue lpShape0 lpCombo0_6 30 = (-39:ℤ) := by decide +kernel
private theorem lpChunk0_6_31 : lpChunkValue lpShape0 lpCombo0_6 31 = (-53:ℤ) := by decide +kernel
private theorem lpAll0_6 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_6 j.val = lpChunkClaim0_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_6_0
  · exact lpChunk0_6_1
  · exact lpChunk0_6_2
  · exact lpChunk0_6_3
  · exact lpChunk0_6_4
  · exact lpChunk0_6_5
  · exact lpChunk0_6_6
  · exact lpChunk0_6_7
  · exact lpChunk0_6_8
  · exact lpChunk0_6_9
  · exact lpChunk0_6_10
  · exact lpChunk0_6_11
  · exact lpChunk0_6_12
  · exact lpChunk0_6_13
  · exact lpChunk0_6_14
  · exact lpChunk0_6_15
  · exact lpChunk0_6_16
  · exact lpChunk0_6_17
  · exact lpChunk0_6_18
  · exact lpChunk0_6_19
  · exact lpChunk0_6_20
  · exact lpChunk0_6_21
  · exact lpChunk0_6_22
  · exact lpChunk0_6_23
  · exact lpChunk0_6_24
  · exact lpChunk0_6_25
  · exact lpChunk0_6_26
  · exact lpChunk0_6_27
  · exact lpChunk0_6_28
  · exact lpChunk0_6_29
  · exact lpChunk0_6_30
  · exact lpChunk0_6_31
def lpNode0_6 : ShapeUnsat lpShape0 1 lpAssume0_6 := .leaf lpCombo0_6
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_6 lpCombo0_6 (fun j => lpChunkClaim0_6[j]!)
    (by decide +kernel) lpAll0_6 (by decide +kernel))

#print axioms lpNode0_6

end UnionClosedBoundary.NineMask
