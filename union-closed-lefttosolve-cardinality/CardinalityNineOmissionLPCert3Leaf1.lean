import CardinalityNineOmissionLPCert3Data
import CardinalityNineOmissionLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_1 : List ℤ := [0, 0, 0, -4, 0, 0, 0, 0, -10, -27, -26, -65, 0, 0, 0, 0, 0, -1, -1, -9, 0, 0, 0, 0, -6, 0, -5, -19, -18, -51, -50, -97]
private theorem lpChunk3_1_0 : lpChunkValue lpShape3 lpCombo3_1 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_1 : lpChunkValue lpShape3 lpCombo3_1 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_2 : lpChunkValue lpShape3 lpCombo3_1 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_3 : lpChunkValue lpShape3 lpCombo3_1 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_1_4 : lpChunkValue lpShape3 lpCombo3_1 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_5 : lpChunkValue lpShape3 lpCombo3_1 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_6 : lpChunkValue lpShape3 lpCombo3_1 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_7 : lpChunkValue lpShape3 lpCombo3_1 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_8 : lpChunkValue lpShape3 lpCombo3_1 8 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_1_9 : lpChunkValue lpShape3 lpCombo3_1 9 = (-27:ℤ) := by decide +kernel
private theorem lpChunk3_1_10 : lpChunkValue lpShape3 lpCombo3_1 10 = (-26:ℤ) := by decide +kernel
private theorem lpChunk3_1_11 : lpChunkValue lpShape3 lpCombo3_1 11 = (-65:ℤ) := by decide +kernel
private theorem lpChunk3_1_12 : lpChunkValue lpShape3 lpCombo3_1 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_13 : lpChunkValue lpShape3 lpCombo3_1 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_14 : lpChunkValue lpShape3 lpCombo3_1 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_15 : lpChunkValue lpShape3 lpCombo3_1 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_16 : lpChunkValue lpShape3 lpCombo3_1 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_17 : lpChunkValue lpShape3 lpCombo3_1 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_1_18 : lpChunkValue lpShape3 lpCombo3_1 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_1_19 : lpChunkValue lpShape3 lpCombo3_1 19 = (-9:ℤ) := by decide +kernel
private theorem lpChunk3_1_20 : lpChunkValue lpShape3 lpCombo3_1 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_21 : lpChunkValue lpShape3 lpCombo3_1 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_22 : lpChunkValue lpShape3 lpCombo3_1 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_23 : lpChunkValue lpShape3 lpCombo3_1 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_24 : lpChunkValue lpShape3 lpCombo3_1 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk3_1_25 : lpChunkValue lpShape3 lpCombo3_1 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_1_26 : lpChunkValue lpShape3 lpCombo3_1 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_1_27 : lpChunkValue lpShape3 lpCombo3_1 27 = (-19:ℤ) := by decide +kernel
private theorem lpChunk3_1_28 : lpChunkValue lpShape3 lpCombo3_1 28 = (-18:ℤ) := by decide +kernel
private theorem lpChunk3_1_29 : lpChunkValue lpShape3 lpCombo3_1 29 = (-51:ℤ) := by decide +kernel
private theorem lpChunk3_1_30 : lpChunkValue lpShape3 lpCombo3_1 30 = (-50:ℤ) := by decide +kernel
private theorem lpChunk3_1_31 : lpChunkValue lpShape3 lpCombo3_1 31 = (-97:ℤ) := by decide +kernel
private theorem lpAll3_1 : ∀ j : Fin 32, lpChunkValue lpShape3 lpCombo3_1 j.val = lpChunkClaim3_1[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_1_0
  · exact lpChunk3_1_1
  · exact lpChunk3_1_2
  · exact lpChunk3_1_3
  · exact lpChunk3_1_4
  · exact lpChunk3_1_5
  · exact lpChunk3_1_6
  · exact lpChunk3_1_7
  · exact lpChunk3_1_8
  · exact lpChunk3_1_9
  · exact lpChunk3_1_10
  · exact lpChunk3_1_11
  · exact lpChunk3_1_12
  · exact lpChunk3_1_13
  · exact lpChunk3_1_14
  · exact lpChunk3_1_15
  · exact lpChunk3_1_16
  · exact lpChunk3_1_17
  · exact lpChunk3_1_18
  · exact lpChunk3_1_19
  · exact lpChunk3_1_20
  · exact lpChunk3_1_21
  · exact lpChunk3_1_22
  · exact lpChunk3_1_23
  · exact lpChunk3_1_24
  · exact lpChunk3_1_25
  · exact lpChunk3_1_26
  · exact lpChunk3_1_27
  · exact lpChunk3_1_28
  · exact lpChunk3_1_29
  · exact lpChunk3_1_30
  · exact lpChunk3_1_31
def lpNode3_1 : ShapeUnsat lpShape3 1 lpAssume3_1 := .leaf lpCombo3_1
  (lpPass_from_chunks lpShape3 (shapeHigh lpShape3) 1 lpAssume3_1 lpCombo3_1 (fun j => lpChunkClaim3_1[j]!)
    (by decide +kernel) lpAll3_1 (by decide +kernel))

#print axioms lpNode3_1

end UnionClosedBoundary.NineMask
