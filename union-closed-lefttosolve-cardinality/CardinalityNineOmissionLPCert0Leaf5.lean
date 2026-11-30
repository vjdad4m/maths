import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, -21, 0, -18, -17, -51, 0, 0, 0, -22, 0, -22, -22, -61, 0, -17, -16, -56, -20, -56, -51, -97]
private theorem lpChunk0_5_0 : lpChunkValue lpShape0 lpCombo0_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_1 : lpChunkValue lpShape0 lpCombo0_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_2 : lpChunkValue lpShape0 lpCombo0_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_3 : lpChunkValue lpShape0 lpCombo0_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_4 : lpChunkValue lpShape0 lpCombo0_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_5 : lpChunkValue lpShape0 lpCombo0_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_6 : lpChunkValue lpShape0 lpCombo0_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_7 : lpChunkValue lpShape0 lpCombo0_5 7 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_5_8 : lpChunkValue lpShape0 lpCombo0_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_9 : lpChunkValue lpShape0 lpCombo0_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_10 : lpChunkValue lpShape0 lpCombo0_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_11 : lpChunkValue lpShape0 lpCombo0_5 11 = (-21:ℤ) := by decide +kernel
private theorem lpChunk0_5_12 : lpChunkValue lpShape0 lpCombo0_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_13 : lpChunkValue lpShape0 lpCombo0_5 13 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_5_14 : lpChunkValue lpShape0 lpCombo0_5 14 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_5_15 : lpChunkValue lpShape0 lpCombo0_5 15 = (-51:ℤ) := by decide +kernel
private theorem lpChunk0_5_16 : lpChunkValue lpShape0 lpCombo0_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_17 : lpChunkValue lpShape0 lpCombo0_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_18 : lpChunkValue lpShape0 lpCombo0_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_19 : lpChunkValue lpShape0 lpCombo0_5 19 = (-22:ℤ) := by decide +kernel
private theorem lpChunk0_5_20 : lpChunkValue lpShape0 lpCombo0_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_21 : lpChunkValue lpShape0 lpCombo0_5 21 = (-22:ℤ) := by decide +kernel
private theorem lpChunk0_5_22 : lpChunkValue lpShape0 lpCombo0_5 22 = (-22:ℤ) := by decide +kernel
private theorem lpChunk0_5_23 : lpChunkValue lpShape0 lpCombo0_5 23 = (-61:ℤ) := by decide +kernel
private theorem lpChunk0_5_24 : lpChunkValue lpShape0 lpCombo0_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_5_25 : lpChunkValue lpShape0 lpCombo0_5 25 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_5_26 : lpChunkValue lpShape0 lpCombo0_5 26 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_5_27 : lpChunkValue lpShape0 lpCombo0_5 27 = (-56:ℤ) := by decide +kernel
private theorem lpChunk0_5_28 : lpChunkValue lpShape0 lpCombo0_5 28 = (-20:ℤ) := by decide +kernel
private theorem lpChunk0_5_29 : lpChunkValue lpShape0 lpCombo0_5 29 = (-56:ℤ) := by decide +kernel
private theorem lpChunk0_5_30 : lpChunkValue lpShape0 lpCombo0_5 30 = (-51:ℤ) := by decide +kernel
private theorem lpChunk0_5_31 : lpChunkValue lpShape0 lpCombo0_5 31 = (-97:ℤ) := by decide +kernel
private theorem lpAll0_5 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_5 j.val = lpChunkClaim0_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_5_0
  · exact lpChunk0_5_1
  · exact lpChunk0_5_2
  · exact lpChunk0_5_3
  · exact lpChunk0_5_4
  · exact lpChunk0_5_5
  · exact lpChunk0_5_6
  · exact lpChunk0_5_7
  · exact lpChunk0_5_8
  · exact lpChunk0_5_9
  · exact lpChunk0_5_10
  · exact lpChunk0_5_11
  · exact lpChunk0_5_12
  · exact lpChunk0_5_13
  · exact lpChunk0_5_14
  · exact lpChunk0_5_15
  · exact lpChunk0_5_16
  · exact lpChunk0_5_17
  · exact lpChunk0_5_18
  · exact lpChunk0_5_19
  · exact lpChunk0_5_20
  · exact lpChunk0_5_21
  · exact lpChunk0_5_22
  · exact lpChunk0_5_23
  · exact lpChunk0_5_24
  · exact lpChunk0_5_25
  · exact lpChunk0_5_26
  · exact lpChunk0_5_27
  · exact lpChunk0_5_28
  · exact lpChunk0_5_29
  · exact lpChunk0_5_30
  · exact lpChunk0_5_31
def lpNode0_5 : ShapeUnsat lpShape0 1 lpAssume0_5 := .leaf lpCombo0_5
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_5 lpCombo0_5 (fun j => lpChunkClaim0_5[j]!)
    (by decide +kernel) lpAll0_5 (by decide +kernel))

#print axioms lpNode0_5

end UnionClosedBoundary.NineMask
