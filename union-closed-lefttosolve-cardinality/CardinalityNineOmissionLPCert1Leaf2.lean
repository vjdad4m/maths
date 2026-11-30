import CardinalityNineOmissionLPCert1Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim1_2 : List ℤ := [0, -10, -8, -42, -10, -42, -42, -114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, -24, -1, -8, -10, -49, -9, -50, -50, -140]
private theorem lpChunk1_2_0 : lpChunkValue lpShape1 lpCombo1_2 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_1 : lpChunkValue lpShape1 lpCombo1_2 1 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_2_2 : lpChunkValue lpShape1 lpCombo1_2 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_2_3 : lpChunkValue lpShape1 lpCombo1_2 3 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_2_4 : lpChunkValue lpShape1 lpCombo1_2 4 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_2_5 : lpChunkValue lpShape1 lpCombo1_2 5 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_2_6 : lpChunkValue lpShape1 lpCombo1_2 6 = (-42:ℤ) := by decide +kernel
private theorem lpChunk1_2_7 : lpChunkValue lpShape1 lpCombo1_2 7 = (-114:ℤ) := by decide +kernel
private theorem lpChunk1_2_8 : lpChunkValue lpShape1 lpCombo1_2 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_9 : lpChunkValue lpShape1 lpCombo1_2 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_10 : lpChunkValue lpShape1 lpCombo1_2 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_11 : lpChunkValue lpShape1 lpCombo1_2 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_12 : lpChunkValue lpShape1 lpCombo1_2 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_13 : lpChunkValue lpShape1 lpCombo1_2 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_14 : lpChunkValue lpShape1 lpCombo1_2 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_15 : lpChunkValue lpShape1 lpCombo1_2 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_16 : lpChunkValue lpShape1 lpCombo1_2 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_17 : lpChunkValue lpShape1 lpCombo1_2 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_18 : lpChunkValue lpShape1 lpCombo1_2 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_19 : lpChunkValue lpShape1 lpCombo1_2 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_20 : lpChunkValue lpShape1 lpCombo1_2 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_21 : lpChunkValue lpShape1 lpCombo1_2 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk1_2_22 : lpChunkValue lpShape1 lpCombo1_2 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk1_2_23 : lpChunkValue lpShape1 lpCombo1_2 23 = (-24:ℤ) := by decide +kernel
private theorem lpChunk1_2_24 : lpChunkValue lpShape1 lpCombo1_2 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk1_2_25 : lpChunkValue lpShape1 lpCombo1_2 25 = (-8:ℤ) := by decide +kernel
private theorem lpChunk1_2_26 : lpChunkValue lpShape1 lpCombo1_2 26 = (-10:ℤ) := by decide +kernel
private theorem lpChunk1_2_27 : lpChunkValue lpShape1 lpCombo1_2 27 = (-49:ℤ) := by decide +kernel
private theorem lpChunk1_2_28 : lpChunkValue lpShape1 lpCombo1_2 28 = (-9:ℤ) := by decide +kernel
private theorem lpChunk1_2_29 : lpChunkValue lpShape1 lpCombo1_2 29 = (-50:ℤ) := by decide +kernel
private theorem lpChunk1_2_30 : lpChunkValue lpShape1 lpCombo1_2 30 = (-50:ℤ) := by decide +kernel
private theorem lpChunk1_2_31 : lpChunkValue lpShape1 lpCombo1_2 31 = (-140:ℤ) := by decide +kernel
private theorem lpAll1_2 : ∀ j : Fin 32, lpChunkValue lpShape1 lpCombo1_2 j.val = lpChunkClaim1_2[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk1_2_0
  · exact lpChunk1_2_1
  · exact lpChunk1_2_2
  · exact lpChunk1_2_3
  · exact lpChunk1_2_4
  · exact lpChunk1_2_5
  · exact lpChunk1_2_6
  · exact lpChunk1_2_7
  · exact lpChunk1_2_8
  · exact lpChunk1_2_9
  · exact lpChunk1_2_10
  · exact lpChunk1_2_11
  · exact lpChunk1_2_12
  · exact lpChunk1_2_13
  · exact lpChunk1_2_14
  · exact lpChunk1_2_15
  · exact lpChunk1_2_16
  · exact lpChunk1_2_17
  · exact lpChunk1_2_18
  · exact lpChunk1_2_19
  · exact lpChunk1_2_20
  · exact lpChunk1_2_21
  · exact lpChunk1_2_22
  · exact lpChunk1_2_23
  · exact lpChunk1_2_24
  · exact lpChunk1_2_25
  · exact lpChunk1_2_26
  · exact lpChunk1_2_27
  · exact lpChunk1_2_28
  · exact lpChunk1_2_29
  · exact lpChunk1_2_30
  · exact lpChunk1_2_31
def lpNode1_2 : ShapeUnsat lpShape1 1 lpAssume1_2 := .leaf lpCombo1_2
  (lpPass_from_chunks lpShape1 (shapeHigh lpShape1) 1 lpAssume1_2 lpCombo1_2 (fun j => lpChunkClaim1_2[j]!)
    (by decide +kernel) lpAll1_2 (by decide +kernel))

#print axioms lpNode1_2

end UnionClosedBoundary.NineMask
