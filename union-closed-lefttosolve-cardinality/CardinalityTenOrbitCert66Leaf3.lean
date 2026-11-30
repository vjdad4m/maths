import CardinalityTenOrbitCert66Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim66_3 : List ℤ := [0, 0, 0, -3, 0, -3, -3, -33, 0, -3, -3, -34, -3, -34, -32, -53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, -1, -2, 0, -1, 0, 0, -58]
private theorem lpChunk66_3_0 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_1 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_2 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_3 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 3 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_3_4 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_5 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 5 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_3_6 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_3_7 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 7 = (-33:ℤ) := by decide +kernel
private theorem lpChunk66_3_8 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_9 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_3_10 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_3_11 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 11 = (-34:ℤ) := by decide +kernel
private theorem lpChunk66_3_12 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_3_13 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 13 = (-34:ℤ) := by decide +kernel
private theorem lpChunk66_3_14 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 14 = (-32:ℤ) := by decide +kernel
private theorem lpChunk66_3_15 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 15 = (-53:ℤ) := by decide +kernel
private theorem lpChunk66_3_16 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_17 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_18 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_19 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_20 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_21 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_22 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_23 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_24 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_25 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_26 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_27 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_28 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_29 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_30 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_31 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_32 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_33 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_34 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_35 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_36 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_37 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_38 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_39 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_40 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_41 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_42 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_43 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_44 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_45 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_46 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_47 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_48 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_49 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_50 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_51 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_3_52 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_53 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 53 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_3_54 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_3_55 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_56 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_57 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_3_58 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_3_59 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_60 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_3_61 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_62 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_3_63 : lpSparseChunkValue tenOrbitShape66 lpCombo66_3 63 = (-58:ℤ) := by decide +kernel
private theorem lpAll66_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape66 lpCombo66_3 j.val = lpChunkClaim66_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk66_3_0
  · exact lpChunk66_3_1
  · exact lpChunk66_3_2
  · exact lpChunk66_3_3
  · exact lpChunk66_3_4
  · exact lpChunk66_3_5
  · exact lpChunk66_3_6
  · exact lpChunk66_3_7
  · exact lpChunk66_3_8
  · exact lpChunk66_3_9
  · exact lpChunk66_3_10
  · exact lpChunk66_3_11
  · exact lpChunk66_3_12
  · exact lpChunk66_3_13
  · exact lpChunk66_3_14
  · exact lpChunk66_3_15
  · exact lpChunk66_3_16
  · exact lpChunk66_3_17
  · exact lpChunk66_3_18
  · exact lpChunk66_3_19
  · exact lpChunk66_3_20
  · exact lpChunk66_3_21
  · exact lpChunk66_3_22
  · exact lpChunk66_3_23
  · exact lpChunk66_3_24
  · exact lpChunk66_3_25
  · exact lpChunk66_3_26
  · exact lpChunk66_3_27
  · exact lpChunk66_3_28
  · exact lpChunk66_3_29
  · exact lpChunk66_3_30
  · exact lpChunk66_3_31
  · exact lpChunk66_3_32
  · exact lpChunk66_3_33
  · exact lpChunk66_3_34
  · exact lpChunk66_3_35
  · exact lpChunk66_3_36
  · exact lpChunk66_3_37
  · exact lpChunk66_3_38
  · exact lpChunk66_3_39
  · exact lpChunk66_3_40
  · exact lpChunk66_3_41
  · exact lpChunk66_3_42
  · exact lpChunk66_3_43
  · exact lpChunk66_3_44
  · exact lpChunk66_3_45
  · exact lpChunk66_3_46
  · exact lpChunk66_3_47
  · exact lpChunk66_3_48
  · exact lpChunk66_3_49
  · exact lpChunk66_3_50
  · exact lpChunk66_3_51
  · exact lpChunk66_3_52
  · exact lpChunk66_3_53
  · exact lpChunk66_3_54
  · exact lpChunk66_3_55
  · exact lpChunk66_3_56
  · exact lpChunk66_3_57
  · exact lpChunk66_3_58
  · exact lpChunk66_3_59
  · exact lpChunk66_3_60
  · exact lpChunk66_3_61
  · exact lpChunk66_3_62
  · exact lpChunk66_3_63
def lpNode66_3 : ShapeUnsat 10 tenOrbitShape66 lpAssume66_3 := .leaf lpCombo66_3
  (lpPass_from_sparse_chunks tenOrbitShape66 (shapeKnown 10 tenOrbitShape66) lpAssume66_3 lpCombo66_3 (fun j => lpChunkClaim66_3[j]!)
    (by decide +kernel) lpAll66_3 (by decide +kernel))

#print axioms lpNode66_3

end UnionClosedBoundary.FiniteMask
