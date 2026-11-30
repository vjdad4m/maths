import CardinalityNineOmissionLPCert1Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_3 : List ℤ := [-6, -20, -18, -34, -20, -34, -37, -40, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -2, -1, -2, -2, -2, -2, -4, -3, -3, -4, -4, -4, -3]
private theorem lpChunk1_3_0 : lpChunkValue lpShape1 lpCombo1_3 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_3_1 : lpChunkValue lpShape1 lpCombo1_3 1 = (-20:ℤ) := by decide +kernel
private theorem lpChunk1_3_2 : lpChunkValue lpShape1 lpCombo1_3 2 = (-18:ℤ) := by decide +kernel
private theorem lpChunk1_3_3 : lpChunkValue lpShape1 lpCombo1_3 3 = (-34:ℤ) := by decide +kernel
private theorem lpChunk1_3_4 : lpChunkValue lpShape1 lpCombo1_3 4 = (-20:ℤ) := by decide +kernel
private theorem lpChunk1_3_5 : lpChunkValue lpShape1 lpCombo1_3 5 = (-34:ℤ) := by decide +kernel
private theorem lpChunk1_3_6 : lpChunkValue lpShape1 lpCombo1_3 6 = (-37:ℤ) := by decide +kernel
private theorem lpChunk1_3_7 : lpChunkValue lpShape1 lpCombo1_3 7 = (-40:ℤ) := by decide +kernel
private theorem lpChunk1_3_8 : lpChunkValue lpShape1 lpCombo1_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_9 : lpChunkValue lpShape1 lpCombo1_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_10 : lpChunkValue lpShape1 lpCombo1_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_11 : lpChunkValue lpShape1 lpCombo1_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_12 : lpChunkValue lpShape1 lpCombo1_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_13 : lpChunkValue lpShape1 lpCombo1_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_14 : lpChunkValue lpShape1 lpCombo1_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_15 : lpChunkValue lpShape1 lpCombo1_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_16 : lpChunkValue lpShape1 lpCombo1_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_3_17 : lpChunkValue lpShape1 lpCombo1_3 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_3_18 : lpChunkValue lpShape1 lpCombo1_3 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_3_19 : lpChunkValue lpShape1 lpCombo1_3 19 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_20 : lpChunkValue lpShape1 lpCombo1_3 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_3_21 : lpChunkValue lpShape1 lpCombo1_3 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_22 : lpChunkValue lpShape1 lpCombo1_3 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_23 : lpChunkValue lpShape1 lpCombo1_3 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_24 : lpChunkValue lpShape1 lpCombo1_3 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk1_3_25 : lpChunkValue lpShape1 lpCombo1_3 25 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_3_26 : lpChunkValue lpShape1 lpCombo1_3 26 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_3_27 : lpChunkValue lpShape1 lpCombo1_3 27 = (-3:ℤ) := by decide +kernel
private theorem lpChunk1_3_28 : lpChunkValue lpShape1 lpCombo1_3 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_3_29 : lpChunkValue lpShape1 lpCombo1_3 29 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_3_30 : lpChunkValue lpShape1 lpCombo1_3 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk1_3_31 : lpChunkValue lpShape1 lpCombo1_3 31 = (-3:ℤ) := by decide +kernel
private theorem lpAll1_3 : ∀ j : Fin 32, lpChunkValue lpShape1 lpCombo1_3 j.val = lpChunkClaim1_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_3_0
  · exact lpChunk1_3_1
  · exact lpChunk1_3_2
  · exact lpChunk1_3_3
  · exact lpChunk1_3_4
  · exact lpChunk1_3_5
  · exact lpChunk1_3_6
  · exact lpChunk1_3_7
  · exact lpChunk1_3_8
  · exact lpChunk1_3_9
  · exact lpChunk1_3_10
  · exact lpChunk1_3_11
  · exact lpChunk1_3_12
  · exact lpChunk1_3_13
  · exact lpChunk1_3_14
  · exact lpChunk1_3_15
  · exact lpChunk1_3_16
  · exact lpChunk1_3_17
  · exact lpChunk1_3_18
  · exact lpChunk1_3_19
  · exact lpChunk1_3_20
  · exact lpChunk1_3_21
  · exact lpChunk1_3_22
  · exact lpChunk1_3_23
  · exact lpChunk1_3_24
  · exact lpChunk1_3_25
  · exact lpChunk1_3_26
  · exact lpChunk1_3_27
  · exact lpChunk1_3_28
  · exact lpChunk1_3_29
  · exact lpChunk1_3_30
  · exact lpChunk1_3_31
def lpNode1_3 : ShapeUnsat lpShape1 1 lpAssume1_3 := .leaf lpCombo1_3
  (lpPass_from_chunks lpShape1 (shapeHigh lpShape1) 1 lpAssume1_3 lpCombo1_3 (fun j => lpChunkClaim1_3[j]!)
    (by decide +kernel) lpAll1_3 (by decide +kernel))

#print axioms lpNode1_3

end UnionClosedBoundary.NineMask
