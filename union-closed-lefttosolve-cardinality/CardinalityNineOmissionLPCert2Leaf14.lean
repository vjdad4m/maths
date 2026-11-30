import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_14 : List ℤ := [-9, -21, -24, -44, -4, -16, -16, -21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, -13, -14, -13, -4, -2, -2, -1]
private theorem lpChunk2_14_0 : lpChunkValue lpShape2 lpCombo2_14 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_14_1 : lpChunkValue lpShape2 lpCombo2_14 1 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_14_2 : lpChunkValue lpShape2 lpCombo2_14 2 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_14_3 : lpChunkValue lpShape2 lpCombo2_14 3 = (-44:ℤ) := by decide +kernel
private theorem lpChunk2_14_4 : lpChunkValue lpShape2 lpCombo2_14 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_14_5 : lpChunkValue lpShape2 lpCombo2_14 5 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_14_6 : lpChunkValue lpShape2 lpCombo2_14 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_14_7 : lpChunkValue lpShape2 lpCombo2_14 7 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_14_8 : lpChunkValue lpShape2 lpCombo2_14 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_9 : lpChunkValue lpShape2 lpCombo2_14 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_10 : lpChunkValue lpShape2 lpCombo2_14 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_11 : lpChunkValue lpShape2 lpCombo2_14 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_12 : lpChunkValue lpShape2 lpCombo2_14 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_13 : lpChunkValue lpShape2 lpCombo2_14 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_14 : lpChunkValue lpShape2 lpCombo2_14 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_15 : lpChunkValue lpShape2 lpCombo2_14 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_16 : lpChunkValue lpShape2 lpCombo2_14 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_17 : lpChunkValue lpShape2 lpCombo2_14 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_18 : lpChunkValue lpShape2 lpCombo2_14 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_19 : lpChunkValue lpShape2 lpCombo2_14 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_20 : lpChunkValue lpShape2 lpCombo2_14 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_21 : lpChunkValue lpShape2 lpCombo2_14 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_22 : lpChunkValue lpShape2 lpCombo2_14 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_23 : lpChunkValue lpShape2 lpCombo2_14 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_14_24 : lpChunkValue lpShape2 lpCombo2_14 24 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_14_25 : lpChunkValue lpShape2 lpCombo2_14 25 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_14_26 : lpChunkValue lpShape2 lpCombo2_14 26 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_14_27 : lpChunkValue lpShape2 lpCombo2_14 27 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_14_28 : lpChunkValue lpShape2 lpCombo2_14 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_14_29 : lpChunkValue lpShape2 lpCombo2_14 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_14_30 : lpChunkValue lpShape2 lpCombo2_14 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_14_31 : lpChunkValue lpShape2 lpCombo2_14 31 = (-1:ℤ) := by decide +kernel
private theorem lpAll2_14 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_14 j.val = lpChunkClaim2_14[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_14_0
  · exact lpChunk2_14_1
  · exact lpChunk2_14_2
  · exact lpChunk2_14_3
  · exact lpChunk2_14_4
  · exact lpChunk2_14_5
  · exact lpChunk2_14_6
  · exact lpChunk2_14_7
  · exact lpChunk2_14_8
  · exact lpChunk2_14_9
  · exact lpChunk2_14_10
  · exact lpChunk2_14_11
  · exact lpChunk2_14_12
  · exact lpChunk2_14_13
  · exact lpChunk2_14_14
  · exact lpChunk2_14_15
  · exact lpChunk2_14_16
  · exact lpChunk2_14_17
  · exact lpChunk2_14_18
  · exact lpChunk2_14_19
  · exact lpChunk2_14_20
  · exact lpChunk2_14_21
  · exact lpChunk2_14_22
  · exact lpChunk2_14_23
  · exact lpChunk2_14_24
  · exact lpChunk2_14_25
  · exact lpChunk2_14_26
  · exact lpChunk2_14_27
  · exact lpChunk2_14_28
  · exact lpChunk2_14_29
  · exact lpChunk2_14_30
  · exact lpChunk2_14_31
def lpNode2_14 : ShapeUnsat lpShape2 1 lpAssume2_14 := .leaf lpCombo2_14
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_14 lpCombo2_14 (fun j => lpChunkClaim2_14[j]!)
    (by decide +kernel) lpAll2_14 (by decide +kernel))

#print axioms lpNode2_14

end UnionClosedBoundary.NineMask
