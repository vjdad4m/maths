import CardinalityTenOrbitCert42Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim42_4 : List ℤ := [-1, 0, 0, 0, -3, 0, 0, 0, -3, 0, 0, 0, -9, 0, 0, 0, -2, 0, 0, 0, -14, 0, 0, 0, -13, 0, 0, 0, -19, 0, 0, 0, -2, 0, 0, 0, -12, 0, 0, 0, -14, 0, 0, 0, -18, 0, 0, 0, -12, 0, 0, 0, -15, 0, 0, 0, -12, 0, 0, 0, -27, 0, 0, -3]
private theorem lpChunk42_4_0 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk42_4_1 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_2 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_3 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_4 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk42_4_5 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_6 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_7 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_8 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk42_4_9 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_10 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_11 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_12 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 12 = (-9:ℤ) := by decide +kernel
private theorem lpChunk42_4_13 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_14 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_15 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_16 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk42_4_17 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_18 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_19 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_20 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk42_4_21 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_22 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_23 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_24 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 24 = (-13:ℤ) := by decide +kernel
private theorem lpChunk42_4_25 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_26 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_27 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_28 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 28 = (-19:ℤ) := by decide +kernel
private theorem lpChunk42_4_29 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_30 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_31 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_32 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 32 = (-2:ℤ) := by decide +kernel
private theorem lpChunk42_4_33 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_34 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_35 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_36 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 36 = (-12:ℤ) := by decide +kernel
private theorem lpChunk42_4_37 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_38 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_39 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_40 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 40 = (-14:ℤ) := by decide +kernel
private theorem lpChunk42_4_41 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_42 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_43 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_44 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 44 = (-18:ℤ) := by decide +kernel
private theorem lpChunk42_4_45 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_46 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_47 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_48 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 48 = (-12:ℤ) := by decide +kernel
private theorem lpChunk42_4_49 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_50 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_51 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_52 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 52 = (-15:ℤ) := by decide +kernel
private theorem lpChunk42_4_53 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_54 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_55 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_56 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 56 = (-12:ℤ) := by decide +kernel
private theorem lpChunk42_4_57 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_58 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_59 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_60 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 60 = (-27:ℤ) := by decide +kernel
private theorem lpChunk42_4_61 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_62 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_4_63 : lpSparseChunkValue tenOrbitShape42 lpCombo42_4 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll42_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape42 lpCombo42_4 j.val = lpChunkClaim42_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk42_4_0
  · exact lpChunk42_4_1
  · exact lpChunk42_4_2
  · exact lpChunk42_4_3
  · exact lpChunk42_4_4
  · exact lpChunk42_4_5
  · exact lpChunk42_4_6
  · exact lpChunk42_4_7
  · exact lpChunk42_4_8
  · exact lpChunk42_4_9
  · exact lpChunk42_4_10
  · exact lpChunk42_4_11
  · exact lpChunk42_4_12
  · exact lpChunk42_4_13
  · exact lpChunk42_4_14
  · exact lpChunk42_4_15
  · exact lpChunk42_4_16
  · exact lpChunk42_4_17
  · exact lpChunk42_4_18
  · exact lpChunk42_4_19
  · exact lpChunk42_4_20
  · exact lpChunk42_4_21
  · exact lpChunk42_4_22
  · exact lpChunk42_4_23
  · exact lpChunk42_4_24
  · exact lpChunk42_4_25
  · exact lpChunk42_4_26
  · exact lpChunk42_4_27
  · exact lpChunk42_4_28
  · exact lpChunk42_4_29
  · exact lpChunk42_4_30
  · exact lpChunk42_4_31
  · exact lpChunk42_4_32
  · exact lpChunk42_4_33
  · exact lpChunk42_4_34
  · exact lpChunk42_4_35
  · exact lpChunk42_4_36
  · exact lpChunk42_4_37
  · exact lpChunk42_4_38
  · exact lpChunk42_4_39
  · exact lpChunk42_4_40
  · exact lpChunk42_4_41
  · exact lpChunk42_4_42
  · exact lpChunk42_4_43
  · exact lpChunk42_4_44
  · exact lpChunk42_4_45
  · exact lpChunk42_4_46
  · exact lpChunk42_4_47
  · exact lpChunk42_4_48
  · exact lpChunk42_4_49
  · exact lpChunk42_4_50
  · exact lpChunk42_4_51
  · exact lpChunk42_4_52
  · exact lpChunk42_4_53
  · exact lpChunk42_4_54
  · exact lpChunk42_4_55
  · exact lpChunk42_4_56
  · exact lpChunk42_4_57
  · exact lpChunk42_4_58
  · exact lpChunk42_4_59
  · exact lpChunk42_4_60
  · exact lpChunk42_4_61
  · exact lpChunk42_4_62
  · exact lpChunk42_4_63
def lpNode42_4 : ShapeUnsat 10 tenOrbitShape42 lpAssume42_4 := .leaf lpCombo42_4
  (lpPass_from_sparse_chunks tenOrbitShape42 (shapeKnown 10 tenOrbitShape42) lpAssume42_4 lpCombo42_4 (fun j => lpChunkClaim42_4[j]!)
    (by decide +kernel) lpAll42_4 (by decide +kernel))

#print axioms lpNode42_4

end UnionClosedBoundary.FiniteMask
