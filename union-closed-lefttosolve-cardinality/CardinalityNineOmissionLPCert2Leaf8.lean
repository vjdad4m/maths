import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_8 : List ℤ := [-10, -16, -16, -10, -13, -10, -8, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, -24, -26, -7, -24, -9, -7, -1]
private theorem lpChunk2_8_0 : lpChunkValue lpShape2 lpCombo2_8 0 = (-10:ℤ) := by decide +kernel
private theorem lpChunk2_8_1 : lpChunkValue lpShape2 lpCombo2_8 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_8_2 : lpChunkValue lpShape2 lpCombo2_8 2 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_8_3 : lpChunkValue lpShape2 lpCombo2_8 3 = (-10:ℤ) := by decide +kernel
private theorem lpChunk2_8_4 : lpChunkValue lpShape2 lpCombo2_8 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_8_5 : lpChunkValue lpShape2 lpCombo2_8 5 = (-10:ℤ) := by decide +kernel
private theorem lpChunk2_8_6 : lpChunkValue lpShape2 lpCombo2_8 6 = (-8:ℤ) := by decide +kernel
private theorem lpChunk2_8_7 : lpChunkValue lpShape2 lpCombo2_8 7 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_8_8 : lpChunkValue lpShape2 lpCombo2_8 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_9 : lpChunkValue lpShape2 lpCombo2_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_10 : lpChunkValue lpShape2 lpCombo2_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_11 : lpChunkValue lpShape2 lpCombo2_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_12 : lpChunkValue lpShape2 lpCombo2_8 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_13 : lpChunkValue lpShape2 lpCombo2_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_14 : lpChunkValue lpShape2 lpCombo2_8 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_15 : lpChunkValue lpShape2 lpCombo2_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_16 : lpChunkValue lpShape2 lpCombo2_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_17 : lpChunkValue lpShape2 lpCombo2_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_18 : lpChunkValue lpShape2 lpCombo2_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_19 : lpChunkValue lpShape2 lpCombo2_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_20 : lpChunkValue lpShape2 lpCombo2_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_21 : lpChunkValue lpShape2 lpCombo2_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_22 : lpChunkValue lpShape2 lpCombo2_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_23 : lpChunkValue lpShape2 lpCombo2_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_8_24 : lpChunkValue lpShape2 lpCombo2_8 24 = (-42:ℤ) := by decide +kernel
private theorem lpChunk2_8_25 : lpChunkValue lpShape2 lpCombo2_8 25 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_8_26 : lpChunkValue lpShape2 lpCombo2_8 26 = (-26:ℤ) := by decide +kernel
private theorem lpChunk2_8_27 : lpChunkValue lpShape2 lpCombo2_8 27 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_8_28 : lpChunkValue lpShape2 lpCombo2_8 28 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_8_29 : lpChunkValue lpShape2 lpCombo2_8 29 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_8_30 : lpChunkValue lpShape2 lpCombo2_8 30 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_8_31 : lpChunkValue lpShape2 lpCombo2_8 31 = (-1:ℤ) := by decide +kernel
private theorem lpAll2_8 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_8 j.val = lpChunkClaim2_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_8_0
  · exact lpChunk2_8_1
  · exact lpChunk2_8_2
  · exact lpChunk2_8_3
  · exact lpChunk2_8_4
  · exact lpChunk2_8_5
  · exact lpChunk2_8_6
  · exact lpChunk2_8_7
  · exact lpChunk2_8_8
  · exact lpChunk2_8_9
  · exact lpChunk2_8_10
  · exact lpChunk2_8_11
  · exact lpChunk2_8_12
  · exact lpChunk2_8_13
  · exact lpChunk2_8_14
  · exact lpChunk2_8_15
  · exact lpChunk2_8_16
  · exact lpChunk2_8_17
  · exact lpChunk2_8_18
  · exact lpChunk2_8_19
  · exact lpChunk2_8_20
  · exact lpChunk2_8_21
  · exact lpChunk2_8_22
  · exact lpChunk2_8_23
  · exact lpChunk2_8_24
  · exact lpChunk2_8_25
  · exact lpChunk2_8_26
  · exact lpChunk2_8_27
  · exact lpChunk2_8_28
  · exact lpChunk2_8_29
  · exact lpChunk2_8_30
  · exact lpChunk2_8_31
def lpNode2_8 : ShapeUnsat lpShape2 1 lpAssume2_8 := .leaf lpCombo2_8
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_8 lpCombo2_8 (fun j => lpChunkClaim2_8[j]!)
    (by decide +kernel) lpAll2_8 (by decide +kernel))

#print axioms lpNode2_8

end UnionClosedBoundary.NineMask
