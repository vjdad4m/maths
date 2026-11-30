import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_12 : List ℤ := [-17, -29, -27, -21, -28, -20, -20, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -21, -9, -9, -2, -5, -2, 0, 0]
private theorem lpChunk2_12_0 : lpChunkValue lpShape2 lpCombo2_12 0 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_12_1 : lpChunkValue lpShape2 lpCombo2_12 1 = (-29:ℤ) := by decide +kernel
private theorem lpChunk2_12_2 : lpChunkValue lpShape2 lpCombo2_12 2 = (-27:ℤ) := by decide +kernel
private theorem lpChunk2_12_3 : lpChunkValue lpShape2 lpCombo2_12 3 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_12_4 : lpChunkValue lpShape2 lpCombo2_12 4 = (-28:ℤ) := by decide +kernel
private theorem lpChunk2_12_5 : lpChunkValue lpShape2 lpCombo2_12 5 = (-20:ℤ) := by decide +kernel
private theorem lpChunk2_12_6 : lpChunkValue lpShape2 lpCombo2_12 6 = (-20:ℤ) := by decide +kernel
private theorem lpChunk2_12_7 : lpChunkValue lpShape2 lpCombo2_12 7 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_12_8 : lpChunkValue lpShape2 lpCombo2_12 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_9 : lpChunkValue lpShape2 lpCombo2_12 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_10 : lpChunkValue lpShape2 lpCombo2_12 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_11 : lpChunkValue lpShape2 lpCombo2_12 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_12 : lpChunkValue lpShape2 lpCombo2_12 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_13 : lpChunkValue lpShape2 lpCombo2_12 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_14 : lpChunkValue lpShape2 lpCombo2_12 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_15 : lpChunkValue lpShape2 lpCombo2_12 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_16 : lpChunkValue lpShape2 lpCombo2_12 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_17 : lpChunkValue lpShape2 lpCombo2_12 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_18 : lpChunkValue lpShape2 lpCombo2_12 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_19 : lpChunkValue lpShape2 lpCombo2_12 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_20 : lpChunkValue lpShape2 lpCombo2_12 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_21 : lpChunkValue lpShape2 lpCombo2_12 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_22 : lpChunkValue lpShape2 lpCombo2_12 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_23 : lpChunkValue lpShape2 lpCombo2_12 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_24 : lpChunkValue lpShape2 lpCombo2_12 24 = (-21:ℤ) := by decide +kernel
private theorem lpChunk2_12_25 : lpChunkValue lpShape2 lpCombo2_12 25 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_12_26 : lpChunkValue lpShape2 lpCombo2_12 26 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_12_27 : lpChunkValue lpShape2 lpCombo2_12 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_12_28 : lpChunkValue lpShape2 lpCombo2_12 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_12_29 : lpChunkValue lpShape2 lpCombo2_12 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_12_30 : lpChunkValue lpShape2 lpCombo2_12 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_12_31 : lpChunkValue lpShape2 lpCombo2_12 31 = (0:ℤ) := by decide +kernel
private theorem lpAll2_12 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_12 j.val = lpChunkClaim2_12[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_12_0
  · exact lpChunk2_12_1
  · exact lpChunk2_12_2
  · exact lpChunk2_12_3
  · exact lpChunk2_12_4
  · exact lpChunk2_12_5
  · exact lpChunk2_12_6
  · exact lpChunk2_12_7
  · exact lpChunk2_12_8
  · exact lpChunk2_12_9
  · exact lpChunk2_12_10
  · exact lpChunk2_12_11
  · exact lpChunk2_12_12
  · exact lpChunk2_12_13
  · exact lpChunk2_12_14
  · exact lpChunk2_12_15
  · exact lpChunk2_12_16
  · exact lpChunk2_12_17
  · exact lpChunk2_12_18
  · exact lpChunk2_12_19
  · exact lpChunk2_12_20
  · exact lpChunk2_12_21
  · exact lpChunk2_12_22
  · exact lpChunk2_12_23
  · exact lpChunk2_12_24
  · exact lpChunk2_12_25
  · exact lpChunk2_12_26
  · exact lpChunk2_12_27
  · exact lpChunk2_12_28
  · exact lpChunk2_12_29
  · exact lpChunk2_12_30
  · exact lpChunk2_12_31
def lpNode2_12 : ShapeUnsat lpShape2 1 lpAssume2_12 := .leaf lpCombo2_12
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_12 lpCombo2_12 (fun j => lpChunkClaim2_12[j]!)
    (by decide +kernel) lpAll2_12 (by decide +kernel))

#print axioms lpNode2_12

end UnionClosedBoundary.NineMask
