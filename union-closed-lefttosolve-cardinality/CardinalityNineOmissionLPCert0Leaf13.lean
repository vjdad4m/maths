import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_13 : List ℤ := [-17, -48, -15, -38, -18, -40, -7, -8, -38, -70, -15, -27, -15, -26, -2, -4, -29, -51, -9, -24, -8, -19, 0, 0, -30, -54, -7, -12, -7, -14, 0, 0]
private theorem lpChunk0_13_0 : lpChunkValue lpShape0 lpCombo0_13 0 = (-17:ℤ) := by decide +kernel
private theorem lpChunk0_13_1 : lpChunkValue lpShape0 lpCombo0_13 1 = (-48:ℤ) := by decide +kernel
private theorem lpChunk0_13_2 : lpChunkValue lpShape0 lpCombo0_13 2 = (-15:ℤ) := by decide +kernel
private theorem lpChunk0_13_3 : lpChunkValue lpShape0 lpCombo0_13 3 = (-38:ℤ) := by decide +kernel
private theorem lpChunk0_13_4 : lpChunkValue lpShape0 lpCombo0_13 4 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_13_5 : lpChunkValue lpShape0 lpCombo0_13 5 = (-40:ℤ) := by decide +kernel
private theorem lpChunk0_13_6 : lpChunkValue lpShape0 lpCombo0_13 6 = (-7:ℤ) := by decide +kernel
private theorem lpChunk0_13_7 : lpChunkValue lpShape0 lpCombo0_13 7 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_13_8 : lpChunkValue lpShape0 lpCombo0_13 8 = (-38:ℤ) := by decide +kernel
private theorem lpChunk0_13_9 : lpChunkValue lpShape0 lpCombo0_13 9 = (-70:ℤ) := by decide +kernel
private theorem lpChunk0_13_10 : lpChunkValue lpShape0 lpCombo0_13 10 = (-15:ℤ) := by decide +kernel
private theorem lpChunk0_13_11 : lpChunkValue lpShape0 lpCombo0_13 11 = (-27:ℤ) := by decide +kernel
private theorem lpChunk0_13_12 : lpChunkValue lpShape0 lpCombo0_13 12 = (-15:ℤ) := by decide +kernel
private theorem lpChunk0_13_13 : lpChunkValue lpShape0 lpCombo0_13 13 = (-26:ℤ) := by decide +kernel
private theorem lpChunk0_13_14 : lpChunkValue lpShape0 lpCombo0_13 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_13_15 : lpChunkValue lpShape0 lpCombo0_13 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk0_13_16 : lpChunkValue lpShape0 lpCombo0_13 16 = (-29:ℤ) := by decide +kernel
private theorem lpChunk0_13_17 : lpChunkValue lpShape0 lpCombo0_13 17 = (-51:ℤ) := by decide +kernel
private theorem lpChunk0_13_18 : lpChunkValue lpShape0 lpCombo0_13 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk0_13_19 : lpChunkValue lpShape0 lpCombo0_13 19 = (-24:ℤ) := by decide +kernel
private theorem lpChunk0_13_20 : lpChunkValue lpShape0 lpCombo0_13 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_13_21 : lpChunkValue lpShape0 lpCombo0_13 21 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_13_22 : lpChunkValue lpShape0 lpCombo0_13 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_13_23 : lpChunkValue lpShape0 lpCombo0_13 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_13_24 : lpChunkValue lpShape0 lpCombo0_13 24 = (-30:ℤ) := by decide +kernel
private theorem lpChunk0_13_25 : lpChunkValue lpShape0 lpCombo0_13 25 = (-54:ℤ) := by decide +kernel
private theorem lpChunk0_13_26 : lpChunkValue lpShape0 lpCombo0_13 26 = (-7:ℤ) := by decide +kernel
private theorem lpChunk0_13_27 : lpChunkValue lpShape0 lpCombo0_13 27 = (-12:ℤ) := by decide +kernel
private theorem lpChunk0_13_28 : lpChunkValue lpShape0 lpCombo0_13 28 = (-7:ℤ) := by decide +kernel
private theorem lpChunk0_13_29 : lpChunkValue lpShape0 lpCombo0_13 29 = (-14:ℤ) := by decide +kernel
private theorem lpChunk0_13_30 : lpChunkValue lpShape0 lpCombo0_13 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_13_31 : lpChunkValue lpShape0 lpCombo0_13 31 = (0:ℤ) := by decide +kernel
private theorem lpAll0_13 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_13 j.val = lpChunkClaim0_13[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_13_0
  · exact lpChunk0_13_1
  · exact lpChunk0_13_2
  · exact lpChunk0_13_3
  · exact lpChunk0_13_4
  · exact lpChunk0_13_5
  · exact lpChunk0_13_6
  · exact lpChunk0_13_7
  · exact lpChunk0_13_8
  · exact lpChunk0_13_9
  · exact lpChunk0_13_10
  · exact lpChunk0_13_11
  · exact lpChunk0_13_12
  · exact lpChunk0_13_13
  · exact lpChunk0_13_14
  · exact lpChunk0_13_15
  · exact lpChunk0_13_16
  · exact lpChunk0_13_17
  · exact lpChunk0_13_18
  · exact lpChunk0_13_19
  · exact lpChunk0_13_20
  · exact lpChunk0_13_21
  · exact lpChunk0_13_22
  · exact lpChunk0_13_23
  · exact lpChunk0_13_24
  · exact lpChunk0_13_25
  · exact lpChunk0_13_26
  · exact lpChunk0_13_27
  · exact lpChunk0_13_28
  · exact lpChunk0_13_29
  · exact lpChunk0_13_30
  · exact lpChunk0_13_31
def lpNode0_13 : ShapeUnsat lpShape0 1 lpAssume0_13 := .leaf lpCombo0_13
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_13 lpCombo0_13 (fun j => lpChunkClaim0_13[j]!)
    (by decide +kernel) lpAll0_13 (by decide +kernel))

#print axioms lpNode0_13

end UnionClosedBoundary.NineMask
