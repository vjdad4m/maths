import CardinalityNineOmissionLPCert2Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_9 : List ℤ := [0, 0, -3, -5, -3, -5, -24, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -14, -6, -52, -20, -50, -69, -123]
private theorem lpChunk2_9_0 : lpChunkValue lpShape2 lpCombo2_9 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_1 : lpChunkValue lpShape2 lpCombo2_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_2 : lpChunkValue lpShape2 lpCombo2_9 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_9_3 : lpChunkValue lpShape2 lpCombo2_9 3 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_9_4 : lpChunkValue lpShape2 lpCombo2_9 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_9_5 : lpChunkValue lpShape2 lpCombo2_9 5 = (-5:ℤ) := by decide +kernel
private theorem lpChunk2_9_6 : lpChunkValue lpShape2 lpCombo2_9 6 = (-24:ℤ) := by decide +kernel
private theorem lpChunk2_9_7 : lpChunkValue lpShape2 lpCombo2_9 7 = (-27:ℤ) := by decide +kernel
private theorem lpChunk2_9_8 : lpChunkValue lpShape2 lpCombo2_9 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_9 : lpChunkValue lpShape2 lpCombo2_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_10 : lpChunkValue lpShape2 lpCombo2_9 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_11 : lpChunkValue lpShape2 lpCombo2_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_12 : lpChunkValue lpShape2 lpCombo2_9 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_13 : lpChunkValue lpShape2 lpCombo2_9 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_14 : lpChunkValue lpShape2 lpCombo2_9 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_15 : lpChunkValue lpShape2 lpCombo2_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_16 : lpChunkValue lpShape2 lpCombo2_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_17 : lpChunkValue lpShape2 lpCombo2_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_18 : lpChunkValue lpShape2 lpCombo2_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_19 : lpChunkValue lpShape2 lpCombo2_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_20 : lpChunkValue lpShape2 lpCombo2_9 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_21 : lpChunkValue lpShape2 lpCombo2_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_22 : lpChunkValue lpShape2 lpCombo2_9 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_23 : lpChunkValue lpShape2 lpCombo2_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_9_24 : lpChunkValue lpShape2 lpCombo2_9 24 = (-9:ℤ) := by decide +kernel
private theorem lpChunk2_9_25 : lpChunkValue lpShape2 lpCombo2_9 25 = (-14:ℤ) := by decide +kernel
private theorem lpChunk2_9_26 : lpChunkValue lpShape2 lpCombo2_9 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk2_9_27 : lpChunkValue lpShape2 lpCombo2_9 27 = (-52:ℤ) := by decide +kernel
private theorem lpChunk2_9_28 : lpChunkValue lpShape2 lpCombo2_9 28 = (-20:ℤ) := by decide +kernel
private theorem lpChunk2_9_29 : lpChunkValue lpShape2 lpCombo2_9 29 = (-50:ℤ) := by decide +kernel
private theorem lpChunk2_9_30 : lpChunkValue lpShape2 lpCombo2_9 30 = (-69:ℤ) := by decide +kernel
private theorem lpChunk2_9_31 : lpChunkValue lpShape2 lpCombo2_9 31 = (-123:ℤ) := by decide +kernel
private theorem lpAll2_9 : ∀ j : Fin 32, lpChunkValue lpShape2 lpCombo2_9 j.val = lpChunkClaim2_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_9_0
  · exact lpChunk2_9_1
  · exact lpChunk2_9_2
  · exact lpChunk2_9_3
  · exact lpChunk2_9_4
  · exact lpChunk2_9_5
  · exact lpChunk2_9_6
  · exact lpChunk2_9_7
  · exact lpChunk2_9_8
  · exact lpChunk2_9_9
  · exact lpChunk2_9_10
  · exact lpChunk2_9_11
  · exact lpChunk2_9_12
  · exact lpChunk2_9_13
  · exact lpChunk2_9_14
  · exact lpChunk2_9_15
  · exact lpChunk2_9_16
  · exact lpChunk2_9_17
  · exact lpChunk2_9_18
  · exact lpChunk2_9_19
  · exact lpChunk2_9_20
  · exact lpChunk2_9_21
  · exact lpChunk2_9_22
  · exact lpChunk2_9_23
  · exact lpChunk2_9_24
  · exact lpChunk2_9_25
  · exact lpChunk2_9_26
  · exact lpChunk2_9_27
  · exact lpChunk2_9_28
  · exact lpChunk2_9_29
  · exact lpChunk2_9_30
  · exact lpChunk2_9_31
def lpNode2_9 : ShapeUnsat lpShape2 1 lpAssume2_9 := .leaf lpCombo2_9
  (lpPass_from_chunks lpShape2 (shapeHigh lpShape2) 1 lpAssume2_9 lpCombo2_9 (fun j => lpChunkClaim2_9[j]!)
    (by decide +kernel) lpAll2_9 (by decide +kernel))

#print axioms lpNode2_9

end UnionClosedBoundary.NineMask
