import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_10 : List ℤ := [-16, -16, -38, -41, -18, -12, -43, -17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -36, -17, -52, -18, -17, -2, -18, -3]
private theorem lpChunk2_10_0 : lpChunkValue lpShape2 lpCombo2_10 0 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_10_1 : lpChunkValue lpShape2 lpCombo2_10 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_10_2 : lpChunkValue lpShape2 lpCombo2_10 2 = (-38:ℤ) := by decide +kernel
private theorem lpChunk2_10_3 : lpChunkValue lpShape2 lpCombo2_10 3 = (-41:ℤ) := by decide +kernel
private theorem lpChunk2_10_4 : lpChunkValue lpShape2 lpCombo2_10 4 = (-18:ℤ) := by decide +kernel
private theorem lpChunk2_10_5 : lpChunkValue lpShape2 lpCombo2_10 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk2_10_6 : lpChunkValue lpShape2 lpCombo2_10 6 = (-43:ℤ) := by decide +kernel
private theorem lpChunk2_10_7 : lpChunkValue lpShape2 lpCombo2_10 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_10_8 : lpChunkValue lpShape2 lpCombo2_10 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_9 : lpChunkValue lpShape2 lpCombo2_10 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_10 : lpChunkValue lpShape2 lpCombo2_10 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_11 : lpChunkValue lpShape2 lpCombo2_10 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_12 : lpChunkValue lpShape2 lpCombo2_10 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_13 : lpChunkValue lpShape2 lpCombo2_10 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_14 : lpChunkValue lpShape2 lpCombo2_10 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_15 : lpChunkValue lpShape2 lpCombo2_10 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_16 : lpChunkValue lpShape2 lpCombo2_10 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_17 : lpChunkValue lpShape2 lpCombo2_10 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_18 : lpChunkValue lpShape2 lpCombo2_10 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_19 : lpChunkValue lpShape2 lpCombo2_10 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_20 : lpChunkValue lpShape2 lpCombo2_10 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_21 : lpChunkValue lpShape2 lpCombo2_10 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_22 : lpChunkValue lpShape2 lpCombo2_10 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_23 : lpChunkValue lpShape2 lpCombo2_10 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_24 : lpChunkValue lpShape2 lpCombo2_10 24 = (-36:ℤ) := by decide +kernel
private theorem lpChunk2_10_25 : lpChunkValue lpShape2 lpCombo2_10 25 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_10_26 : lpChunkValue lpShape2 lpCombo2_10 26 = (-52:ℤ) := by decide +kernel
private theorem lpChunk2_10_27 : lpChunkValue lpShape2 lpCombo2_10 27 = (-18:ℤ) := by decide +kernel
private theorem lpChunk2_10_28 : lpChunkValue lpShape2 lpCombo2_10 28 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_10_29 : lpChunkValue lpShape2 lpCombo2_10 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_10_30 : lpChunkValue lpShape2 lpCombo2_10 30 = (-18:ℤ) := by decide +kernel
private theorem lpChunk2_10_31 : lpChunkValue lpShape2 lpCombo2_10 31 = (-3:ℤ) := by decide +kernel
private theorem lpAll2_10 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_10 j.val = lpChunkClaim2_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_10_0
  · exact lpChunk2_10_1
  · exact lpChunk2_10_2
  · exact lpChunk2_10_3
  · exact lpChunk2_10_4
  · exact lpChunk2_10_5
  · exact lpChunk2_10_6
  · exact lpChunk2_10_7
  · exact lpChunk2_10_8
  · exact lpChunk2_10_9
  · exact lpChunk2_10_10
  · exact lpChunk2_10_11
  · exact lpChunk2_10_12
  · exact lpChunk2_10_13
  · exact lpChunk2_10_14
  · exact lpChunk2_10_15
  · exact lpChunk2_10_16
  · exact lpChunk2_10_17
  · exact lpChunk2_10_18
  · exact lpChunk2_10_19
  · exact lpChunk2_10_20
  · exact lpChunk2_10_21
  · exact lpChunk2_10_22
  · exact lpChunk2_10_23
  · exact lpChunk2_10_24
  · exact lpChunk2_10_25
  · exact lpChunk2_10_26
  · exact lpChunk2_10_27
  · exact lpChunk2_10_28
  · exact lpChunk2_10_29
  · exact lpChunk2_10_30
  · exact lpChunk2_10_31
def lpNode2_10 : ShapeUnsat lpShape2 1 lpAssume2_10 := .leaf lpCombo2_10
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_10 lpCombo2_10 (fun j => lpChunkClaim2_10[j]!)
    (by decide +kernel) lpAll2_10 (by decide +kernel))

#print axioms lpNode2_10

end UnionClosedBoundary.NineMask
