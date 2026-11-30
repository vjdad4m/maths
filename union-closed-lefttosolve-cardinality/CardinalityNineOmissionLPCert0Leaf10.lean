import CardinalityNineOmissionLPCert0Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim0_10 : List ℤ := [-12, -5, -2, 0, -35, -7, -9, 0, -32, -8, -8, 0, -60, -19, -19, 0, -35, -8, -7, 0, -60, -19, -19, 0, -60, -19, -19, 0, -72, -20, -20, 0]
private theorem lpChunk0_10_0 : lpChunkValue lpShape0 lpCombo0_10 0 = (-12:ℤ) := by decide +kernel
private theorem lpChunk0_10_1 : lpChunkValue lpShape0 lpCombo0_10 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk0_10_2 : lpChunkValue lpShape0 lpCombo0_10 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk0_10_3 : lpChunkValue lpShape0 lpCombo0_10 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_4 : lpChunkValue lpShape0 lpCombo0_10 4 = (-35:ℤ) := by decide +kernel
private theorem lpChunk0_10_5 : lpChunkValue lpShape0 lpCombo0_10 5 = (-7:ℤ) := by decide +kernel
private theorem lpChunk0_10_6 : lpChunkValue lpShape0 lpCombo0_10 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk0_10_7 : lpChunkValue lpShape0 lpCombo0_10 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_8 : lpChunkValue lpShape0 lpCombo0_10 8 = (-32:ℤ) := by decide +kernel
private theorem lpChunk0_10_9 : lpChunkValue lpShape0 lpCombo0_10 9 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_10_10 : lpChunkValue lpShape0 lpCombo0_10 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_10_11 : lpChunkValue lpShape0 lpCombo0_10 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_12 : lpChunkValue lpShape0 lpCombo0_10 12 = (-60:ℤ) := by decide +kernel
private theorem lpChunk0_10_13 : lpChunkValue lpShape0 lpCombo0_10 13 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_10_14 : lpChunkValue lpShape0 lpCombo0_10 14 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_10_15 : lpChunkValue lpShape0 lpCombo0_10 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_16 : lpChunkValue lpShape0 lpCombo0_10 16 = (-35:ℤ) := by decide +kernel
private theorem lpChunk0_10_17 : lpChunkValue lpShape0 lpCombo0_10 17 = (-8:ℤ) := by decide +kernel
private theorem lpChunk0_10_18 : lpChunkValue lpShape0 lpCombo0_10 18 = (-7:ℤ) := by decide +kernel
private theorem lpChunk0_10_19 : lpChunkValue lpShape0 lpCombo0_10 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_20 : lpChunkValue lpShape0 lpCombo0_10 20 = (-60:ℤ) := by decide +kernel
private theorem lpChunk0_10_21 : lpChunkValue lpShape0 lpCombo0_10 21 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_10_22 : lpChunkValue lpShape0 lpCombo0_10 22 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_10_23 : lpChunkValue lpShape0 lpCombo0_10 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_24 : lpChunkValue lpShape0 lpCombo0_10 24 = (-60:ℤ) := by decide +kernel
private theorem lpChunk0_10_25 : lpChunkValue lpShape0 lpCombo0_10 25 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_10_26 : lpChunkValue lpShape0 lpCombo0_10 26 = (-19:ℤ) := by decide +kernel
private theorem lpChunk0_10_27 : lpChunkValue lpShape0 lpCombo0_10 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk0_10_28 : lpChunkValue lpShape0 lpCombo0_10 28 = (-72:ℤ) := by decide +kernel
private theorem lpChunk0_10_29 : lpChunkValue lpShape0 lpCombo0_10 29 = (-20:ℤ) := by decide +kernel
private theorem lpChunk0_10_30 : lpChunkValue lpShape0 lpCombo0_10 30 = (-20:ℤ) := by decide +kernel
private theorem lpChunk0_10_31 : lpChunkValue lpShape0 lpCombo0_10 31 = (0:ℤ) := by decide +kernel
private theorem lpAll0_10 : ∀ j : Fin 32, lpChunkValue lpShape0 lpCombo0_10 j.val = lpChunkClaim0_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk0_10_0
  · exact lpChunk0_10_1
  · exact lpChunk0_10_2
  · exact lpChunk0_10_3
  · exact lpChunk0_10_4
  · exact lpChunk0_10_5
  · exact lpChunk0_10_6
  · exact lpChunk0_10_7
  · exact lpChunk0_10_8
  · exact lpChunk0_10_9
  · exact lpChunk0_10_10
  · exact lpChunk0_10_11
  · exact lpChunk0_10_12
  · exact lpChunk0_10_13
  · exact lpChunk0_10_14
  · exact lpChunk0_10_15
  · exact lpChunk0_10_16
  · exact lpChunk0_10_17
  · exact lpChunk0_10_18
  · exact lpChunk0_10_19
  · exact lpChunk0_10_20
  · exact lpChunk0_10_21
  · exact lpChunk0_10_22
  · exact lpChunk0_10_23
  · exact lpChunk0_10_24
  · exact lpChunk0_10_25
  · exact lpChunk0_10_26
  · exact lpChunk0_10_27
  · exact lpChunk0_10_28
  · exact lpChunk0_10_29
  · exact lpChunk0_10_30
  · exact lpChunk0_10_31
def lpNode0_10 : ShapeUnsat lpShape0 1 lpAssume0_10 := .leaf lpCombo0_10
  (lpPass_from_chunks lpShape0 (shapeHigh lpShape0) 1 lpAssume0_10 lpCombo0_10 (fun j => lpChunkClaim0_10[j]!)
    (by decide +kernel) lpAll0_10 (by decide +kernel))

#print axioms lpNode0_10

end UnionClosedBoundary.NineMask
