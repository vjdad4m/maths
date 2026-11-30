import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_15 : List ℤ := [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -26, -23, -24, -12, -23, -13, -14, -3]
private theorem lpChunk2_15_0 : lpChunkValue lpShape2 lpCombo2_15 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_1 : lpChunkValue lpShape2 lpCombo2_15 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_15_2 : lpChunkValue lpShape2 lpCombo2_15 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_3 : lpChunkValue lpShape2 lpCombo2_15 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_4 : lpChunkValue lpShape2 lpCombo2_15 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_5 : lpChunkValue lpShape2 lpCombo2_15 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_6 : lpChunkValue lpShape2 lpCombo2_15 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_7 : lpChunkValue lpShape2 lpCombo2_15 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_8 : lpChunkValue lpShape2 lpCombo2_15 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_9 : lpChunkValue lpShape2 lpCombo2_15 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_10 : lpChunkValue lpShape2 lpCombo2_15 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_11 : lpChunkValue lpShape2 lpCombo2_15 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_12 : lpChunkValue lpShape2 lpCombo2_15 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_13 : lpChunkValue lpShape2 lpCombo2_15 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_14 : lpChunkValue lpShape2 lpCombo2_15 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_15 : lpChunkValue lpShape2 lpCombo2_15 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_16 : lpChunkValue lpShape2 lpCombo2_15 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_17 : lpChunkValue lpShape2 lpCombo2_15 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_18 : lpChunkValue lpShape2 lpCombo2_15 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_19 : lpChunkValue lpShape2 lpCombo2_15 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_20 : lpChunkValue lpShape2 lpCombo2_15 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_21 : lpChunkValue lpShape2 lpCombo2_15 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_22 : lpChunkValue lpShape2 lpCombo2_15 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_23 : lpChunkValue lpShape2 lpCombo2_15 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_15_24 : lpChunkValue lpShape2 lpCombo2_15 24 = (-26:ℤ) := by decide +kernel
private theorem lpChunk2_15_25 : lpChunkValue lpShape2 lpCombo2_15 25 = (-23:ℤ) := by decide +kernel
private theorem lpChunk2_15_26 : lpChunkValue lpShape2 lpCombo2_15 26 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_15_27 : lpChunkValue lpShape2 lpCombo2_15 27 = (-12:ℤ) := by decide +kernel
private theorem lpChunk2_15_28 : lpChunkValue lpShape2 lpCombo2_15 28 = (-23:ℤ) := by decide +kernel
private theorem lpChunk2_15_29 : lpChunkValue lpShape2 lpCombo2_15 29 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_15_30 : lpChunkValue lpShape2 lpCombo2_15 30 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_15_31 : lpChunkValue lpShape2 lpCombo2_15 31 = (-3:ℤ) := by decide +kernel
private theorem lpAll2_15 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_15 j.val = lpChunkClaim2_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_15_0
  · exact lpChunk2_15_1
  · exact lpChunk2_15_2
  · exact lpChunk2_15_3
  · exact lpChunk2_15_4
  · exact lpChunk2_15_5
  · exact lpChunk2_15_6
  · exact lpChunk2_15_7
  · exact lpChunk2_15_8
  · exact lpChunk2_15_9
  · exact lpChunk2_15_10
  · exact lpChunk2_15_11
  · exact lpChunk2_15_12
  · exact lpChunk2_15_13
  · exact lpChunk2_15_14
  · exact lpChunk2_15_15
  · exact lpChunk2_15_16
  · exact lpChunk2_15_17
  · exact lpChunk2_15_18
  · exact lpChunk2_15_19
  · exact lpChunk2_15_20
  · exact lpChunk2_15_21
  · exact lpChunk2_15_22
  · exact lpChunk2_15_23
  · exact lpChunk2_15_24
  · exact lpChunk2_15_25
  · exact lpChunk2_15_26
  · exact lpChunk2_15_27
  · exact lpChunk2_15_28
  · exact lpChunk2_15_29
  · exact lpChunk2_15_30
  · exact lpChunk2_15_31
def lpNode2_15 : ShapeUnsat lpShape2 1 lpAssume2_15 := .leaf lpCombo2_15
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_15 lpCombo2_15 (fun j => lpChunkClaim2_15[j]!)
    (by decide +kernel) lpAll2_15 (by decide +kernel))

#print axioms lpNode2_15

end UnionClosedBoundary.NineMask
