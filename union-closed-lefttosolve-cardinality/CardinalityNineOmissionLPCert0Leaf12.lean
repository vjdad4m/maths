import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_12 : List ℤ := [-16, -23, -23, -20, -24, -18, -13, -9, -22, -16, -15, -7, -13, -5, -5, -1, -19, -15, -13, -6, -13, -5, -4, -1, -12, -5, -4, -1, -3, -1, 0, 0]
private theorem lpChunk0_12_0 : lpChunkValue lpShape0 lpCombo0_12 0 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_12_1 : lpChunkValue lpShape0 lpCombo0_12 1 = (-23:ℤ) := by decide +kernel
private theorem lpChunk0_12_2 : lpChunkValue lpShape0 lpCombo0_12 2 = (-23:ℤ) := by decide +kernel
private theorem lpChunk0_12_3 : lpChunkValue lpShape0 lpCombo0_12 3 = (-20:ℤ) := by decide +kernel
private theorem lpChunk0_12_4 : lpChunkValue lpShape0 lpCombo0_12 4 = (-24:ℤ) := by decide +kernel
private theorem lpChunk0_12_5 : lpChunkValue lpShape0 lpCombo0_12 5 = (-18:ℤ) := by decide +kernel
private theorem lpChunk0_12_6 : lpChunkValue lpShape0 lpCombo0_12 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk0_12_7 : lpChunkValue lpShape0 lpCombo0_12 7 = (-9:ℤ) := by decide +kernel
private theorem lpChunk0_12_8 : lpChunkValue lpShape0 lpCombo0_12 8 = (-22:ℤ) := by decide +kernel
private theorem lpChunk0_12_9 : lpChunkValue lpShape0 lpCombo0_12 9 = (-16:ℤ) := by decide +kernel
private theorem lpChunk0_12_10 : lpChunkValue lpShape0 lpCombo0_12 10 = (-15:ℤ) := by decide +kernel
private theorem lpChunk0_12_11 : lpChunkValue lpShape0 lpCombo0_12 11 = (-7:ℤ) := by decide +kernel
private theorem lpChunk0_12_12 : lpChunkValue lpShape0 lpCombo0_12 12 = (-13:ℤ) := by decide +kernel
private theorem lpChunk0_12_13 : lpChunkValue lpShape0 lpCombo0_12 13 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_12_14 : lpChunkValue lpShape0 lpCombo0_12 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_12_15 : lpChunkValue lpShape0 lpCombo0_12 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk0_12_16 : lpChunkValue lpShape0 lpCombo0_12 16 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_12_17 : lpChunkValue lpShape0 lpCombo0_12 17 = (-15:ℤ) := by decide +kernel
private theorem lpChunk0_12_18 : lpChunkValue lpShape0 lpCombo0_12 18 = (-13:ℤ) := by decide +kernel
private theorem lpChunk0_12_19 : lpChunkValue lpShape0 lpCombo0_12 19 = (-6:ℤ) := by decide +kernel
private theorem lpChunk0_12_20 : lpChunkValue lpShape0 lpCombo0_12 20 = (-13:ℤ) := by decide +kernel
private theorem lpChunk0_12_21 : lpChunkValue lpShape0 lpCombo0_12 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_12_22 : lpChunkValue lpShape0 lpCombo0_12 22 = (-4:ℤ) := by decide +kernel
private theorem lpChunk0_12_23 : lpChunkValue lpShape0 lpCombo0_12 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk0_12_24 : lpChunkValue lpShape0 lpCombo0_12 24 = (-12:ℤ) := by decide +kernel
private theorem lpChunk0_12_25 : lpChunkValue lpShape0 lpCombo0_12 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_12_26 : lpChunkValue lpShape0 lpCombo0_12 26 = (-4:ℤ) := by decide +kernel
private theorem lpChunk0_12_27 : lpChunkValue lpShape0 lpCombo0_12 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk0_12_28 : lpChunkValue lpShape0 lpCombo0_12 28 = (-3:ℤ) := by decide +kernel
private theorem lpChunk0_12_29 : lpChunkValue lpShape0 lpCombo0_12 29 = (-1:ℤ) := by decide +kernel
private theorem lpChunk0_12_30 : lpChunkValue lpShape0 lpCombo0_12 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_12_31 : lpChunkValue lpShape0 lpCombo0_12 31 = (0:ℤ) := by decide +kernel
private theorem lpAll0_12 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_12 j.val = lpChunkClaim0_12[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_12_0
  · exact lpChunk0_12_1
  · exact lpChunk0_12_2
  · exact lpChunk0_12_3
  · exact lpChunk0_12_4
  · exact lpChunk0_12_5
  · exact lpChunk0_12_6
  · exact lpChunk0_12_7
  · exact lpChunk0_12_8
  · exact lpChunk0_12_9
  · exact lpChunk0_12_10
  · exact lpChunk0_12_11
  · exact lpChunk0_12_12
  · exact lpChunk0_12_13
  · exact lpChunk0_12_14
  · exact lpChunk0_12_15
  · exact lpChunk0_12_16
  · exact lpChunk0_12_17
  · exact lpChunk0_12_18
  · exact lpChunk0_12_19
  · exact lpChunk0_12_20
  · exact lpChunk0_12_21
  · exact lpChunk0_12_22
  · exact lpChunk0_12_23
  · exact lpChunk0_12_24
  · exact lpChunk0_12_25
  · exact lpChunk0_12_26
  · exact lpChunk0_12_27
  · exact lpChunk0_12_28
  · exact lpChunk0_12_29
  · exact lpChunk0_12_30
  · exact lpChunk0_12_31
def lpNode0_12 : ShapeUnsat lpShape0 1 lpAssume0_12 := .leaf lpCombo0_12
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_12 lpCombo0_12 (fun j => lpChunkClaim0_12[j]!)
    (by decide +kernel) lpAll0_12 (by decide +kernel))

#print axioms lpNode0_12

end UnionClosedBoundary.NineMask
