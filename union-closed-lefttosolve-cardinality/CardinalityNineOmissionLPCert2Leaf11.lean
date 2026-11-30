import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_11 : List ℤ := [0, 0, 0, -1, 0, -3, -1, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -12, -21, -42, -15, -45, -40, -84]
private theorem lpChunk2_11_0 : lpChunkValue lpShape2 lpCombo2_11 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_1 : lpChunkValue lpShape2 lpCombo2_11 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_2 : lpChunkValue lpShape2 lpCombo2_11 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_3 : lpChunkValue lpShape2 lpCombo2_11 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_11_4 : lpChunkValue lpShape2 lpCombo2_11 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_5 : lpChunkValue lpShape2 lpCombo2_11 5 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_11_6 : lpChunkValue lpShape2 lpCombo2_11 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_11_7 : lpChunkValue lpShape2 lpCombo2_11 7 = (-7:ℤ) := by decide +kernel
private theorem lpChunk2_11_8 : lpChunkValue lpShape2 lpCombo2_11 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_9 : lpChunkValue lpShape2 lpCombo2_11 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_10 : lpChunkValue lpShape2 lpCombo2_11 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_11 : lpChunkValue lpShape2 lpCombo2_11 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_12 : lpChunkValue lpShape2 lpCombo2_11 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_13 : lpChunkValue lpShape2 lpCombo2_11 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_14 : lpChunkValue lpShape2 lpCombo2_11 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_15 : lpChunkValue lpShape2 lpCombo2_11 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_16 : lpChunkValue lpShape2 lpCombo2_11 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_17 : lpChunkValue lpShape2 lpCombo2_11 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_18 : lpChunkValue lpShape2 lpCombo2_11 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_19 : lpChunkValue lpShape2 lpCombo2_11 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_20 : lpChunkValue lpShape2 lpCombo2_11 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_21 : lpChunkValue lpShape2 lpCombo2_11 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_22 : lpChunkValue lpShape2 lpCombo2_11 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_23 : lpChunkValue lpShape2 lpCombo2_11 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_11_24 : lpChunkValue lpShape2 lpCombo2_11 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_11_25 : lpChunkValue lpShape2 lpCombo2_11 25 = (-12:ℤ) := by decide +kernel
private theorem lpChunk2_11_26 : lpChunkValue lpShape2 lpCombo2_11 26 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_11_27 : lpChunkValue lpShape2 lpCombo2_11 27 = (-42:ℤ) := by decide +kernel
private theorem lpChunk2_11_28 : lpChunkValue lpShape2 lpCombo2_11 28 = (-15:ℤ) := by decide +kernel
private theorem lpChunk2_11_29 : lpChunkValue lpShape2 lpCombo2_11 29 = (-45:ℤ) := by decide +kernel
private theorem lpChunk2_11_30 : lpChunkValue lpShape2 lpCombo2_11 30 = (-40:ℤ) := by decide +kernel
private theorem lpChunk2_11_31 : lpChunkValue lpShape2 lpCombo2_11 31 = (-84:ℤ) := by decide +kernel
private theorem lpAll2_11 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_11 j.val = lpChunkClaim2_11[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_11_0
  · exact lpChunk2_11_1
  · exact lpChunk2_11_2
  · exact lpChunk2_11_3
  · exact lpChunk2_11_4
  · exact lpChunk2_11_5
  · exact lpChunk2_11_6
  · exact lpChunk2_11_7
  · exact lpChunk2_11_8
  · exact lpChunk2_11_9
  · exact lpChunk2_11_10
  · exact lpChunk2_11_11
  · exact lpChunk2_11_12
  · exact lpChunk2_11_13
  · exact lpChunk2_11_14
  · exact lpChunk2_11_15
  · exact lpChunk2_11_16
  · exact lpChunk2_11_17
  · exact lpChunk2_11_18
  · exact lpChunk2_11_19
  · exact lpChunk2_11_20
  · exact lpChunk2_11_21
  · exact lpChunk2_11_22
  · exact lpChunk2_11_23
  · exact lpChunk2_11_24
  · exact lpChunk2_11_25
  · exact lpChunk2_11_26
  · exact lpChunk2_11_27
  · exact lpChunk2_11_28
  · exact lpChunk2_11_29
  · exact lpChunk2_11_30
  · exact lpChunk2_11_31
def lpNode2_11 : ShapeUnsat lpShape2 1 lpAssume2_11 := .leaf lpCombo2_11
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_11 lpCombo2_11 (fun j => lpChunkClaim2_11[j]!)
    (by decide +kernel) lpAll2_11 (by decide +kernel))

#print axioms lpNode2_11

end UnionClosedBoundary.NineMask
