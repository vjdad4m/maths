import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_13 : List ℤ := [-6, -7, -7, -4, -35, -46, -43, -22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -2, -1, 0, -22, -6, -9, 0]
private theorem lpChunk2_13_0 : lpChunkValue lpShape2 lpCombo2_13 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_13_1 : lpChunkValue lpShape2 lpCombo2_13 1 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_13_2 : lpChunkValue lpShape2 lpCombo2_13 2 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_13_3 : lpChunkValue lpShape2 lpCombo2_13 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_13_4 : lpChunkValue lpShape2 lpCombo2_13 4 = (-35:ℤ) := by decide +kernel
private theorem lpChunk2_13_5 : lpChunkValue lpShape2 lpCombo2_13 5 = (-46:ℤ) := by decide +kernel
private theorem lpChunk2_13_6 : lpChunkValue lpShape2 lpCombo2_13 6 = (-43:ℤ) := by decide +kernel
private theorem lpChunk2_13_7 : lpChunkValue lpShape2 lpCombo2_13 7 = (-22:ℤ) := by decide +kernel
private theorem lpChunk2_13_8 : lpChunkValue lpShape2 lpCombo2_13 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_9 : lpChunkValue lpShape2 lpCombo2_13 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_10 : lpChunkValue lpShape2 lpCombo2_13 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_11 : lpChunkValue lpShape2 lpCombo2_13 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_12 : lpChunkValue lpShape2 lpCombo2_13 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_13 : lpChunkValue lpShape2 lpCombo2_13 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_14 : lpChunkValue lpShape2 lpCombo2_13 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_15 : lpChunkValue lpShape2 lpCombo2_13 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_16 : lpChunkValue lpShape2 lpCombo2_13 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_17 : lpChunkValue lpShape2 lpCombo2_13 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_18 : lpChunkValue lpShape2 lpCombo2_13 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_19 : lpChunkValue lpShape2 lpCombo2_13 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_20 : lpChunkValue lpShape2 lpCombo2_13 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_21 : lpChunkValue lpShape2 lpCombo2_13 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_22 : lpChunkValue lpShape2 lpCombo2_13 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_23 : lpChunkValue lpShape2 lpCombo2_13 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_24 : lpChunkValue lpShape2 lpCombo2_13 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_13_25 : lpChunkValue lpShape2 lpCombo2_13 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_13_26 : lpChunkValue lpShape2 lpCombo2_13 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_13_27 : lpChunkValue lpShape2 lpCombo2_13 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_13_28 : lpChunkValue lpShape2 lpCombo2_13 28 = (-22:ℤ) := by decide +kernel
private theorem lpChunk2_13_29 : lpChunkValue lpShape2 lpCombo2_13 29 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_13_30 : lpChunkValue lpShape2 lpCombo2_13 30 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_13_31 : lpChunkValue lpShape2 lpCombo2_13 31 = (0:ℤ) := by decide +kernel
private theorem lpAll2_13 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_13 j.val = lpChunkClaim2_13[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_13_0
  · exact lpChunk2_13_1
  · exact lpChunk2_13_2
  · exact lpChunk2_13_3
  · exact lpChunk2_13_4
  · exact lpChunk2_13_5
  · exact lpChunk2_13_6
  · exact lpChunk2_13_7
  · exact lpChunk2_13_8
  · exact lpChunk2_13_9
  · exact lpChunk2_13_10
  · exact lpChunk2_13_11
  · exact lpChunk2_13_12
  · exact lpChunk2_13_13
  · exact lpChunk2_13_14
  · exact lpChunk2_13_15
  · exact lpChunk2_13_16
  · exact lpChunk2_13_17
  · exact lpChunk2_13_18
  · exact lpChunk2_13_19
  · exact lpChunk2_13_20
  · exact lpChunk2_13_21
  · exact lpChunk2_13_22
  · exact lpChunk2_13_23
  · exact lpChunk2_13_24
  · exact lpChunk2_13_25
  · exact lpChunk2_13_26
  · exact lpChunk2_13_27
  · exact lpChunk2_13_28
  · exact lpChunk2_13_29
  · exact lpChunk2_13_30
  · exact lpChunk2_13_31
def lpNode2_13 : ShapeUnsat lpShape2 1 lpAssume2_13 := .leaf lpCombo2_13
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_13 lpCombo2_13 (fun j => lpChunkClaim2_13[j]!)
    (by decide +kernel) lpAll2_13 (by decide +kernel))

#print axioms lpNode2_13

end UnionClosedBoundary.NineMask
