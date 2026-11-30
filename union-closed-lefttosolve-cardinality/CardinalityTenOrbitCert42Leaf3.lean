import CardinalityTenOrbitCert42Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim42_3 : List ℤ := [-8, 0, 0, 0, -6, 0, 0, 0, -32, 0, 0, 0, -9, 0, 0, 0, -11, 0, 0, 0, -1, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, -15, 0, 0, 0, -55, 0, 0, 0, -4, 0, 0, 0, -15, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, -16]
private theorem lpChunk42_3_0 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk42_3_1 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_2 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_3 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_4 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 4 = (-6:ℤ) := by decide +kernel
private theorem lpChunk42_3_5 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_6 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_7 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_8 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 8 = (-32:ℤ) := by decide +kernel
private theorem lpChunk42_3_9 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_10 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_11 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_12 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 12 = (-9:ℤ) := by decide +kernel
private theorem lpChunk42_3_13 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_14 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_15 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_16 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 16 = (-11:ℤ) := by decide +kernel
private theorem lpChunk42_3_17 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_18 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_19 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_20 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk42_3_21 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_22 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_23 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_24 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 24 = (-18:ℤ) := by decide +kernel
private theorem lpChunk42_3_25 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_26 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_27 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_28 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_29 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_30 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_31 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_32 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 32 = (-24:ℤ) := by decide +kernel
private theorem lpChunk42_3_33 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_34 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_35 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_36 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 36 = (-15:ℤ) := by decide +kernel
private theorem lpChunk42_3_37 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_38 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_39 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_40 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 40 = (-55:ℤ) := by decide +kernel
private theorem lpChunk42_3_41 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_42 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_43 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_44 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 44 = (-4:ℤ) := by decide +kernel
private theorem lpChunk42_3_45 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_46 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_47 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_48 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 48 = (-15:ℤ) := by decide +kernel
private theorem lpChunk42_3_49 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_50 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_51 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_52 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_53 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_54 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_55 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_56 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 56 = (-8:ℤ) := by decide +kernel
private theorem lpChunk42_3_57 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_58 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_59 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_60 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_61 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_62 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_3_63 : lpSparseChunkValue tenOrbitShape42 lpCombo42_3 63 = (-16:ℤ) := by decide +kernel
private theorem lpAll42_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape42 lpCombo42_3 j.val = lpChunkClaim42_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk42_3_0
  · exact lpChunk42_3_1
  · exact lpChunk42_3_2
  · exact lpChunk42_3_3
  · exact lpChunk42_3_4
  · exact lpChunk42_3_5
  · exact lpChunk42_3_6
  · exact lpChunk42_3_7
  · exact lpChunk42_3_8
  · exact lpChunk42_3_9
  · exact lpChunk42_3_10
  · exact lpChunk42_3_11
  · exact lpChunk42_3_12
  · exact lpChunk42_3_13
  · exact lpChunk42_3_14
  · exact lpChunk42_3_15
  · exact lpChunk42_3_16
  · exact lpChunk42_3_17
  · exact lpChunk42_3_18
  · exact lpChunk42_3_19
  · exact lpChunk42_3_20
  · exact lpChunk42_3_21
  · exact lpChunk42_3_22
  · exact lpChunk42_3_23
  · exact lpChunk42_3_24
  · exact lpChunk42_3_25
  · exact lpChunk42_3_26
  · exact lpChunk42_3_27
  · exact lpChunk42_3_28
  · exact lpChunk42_3_29
  · exact lpChunk42_3_30
  · exact lpChunk42_3_31
  · exact lpChunk42_3_32
  · exact lpChunk42_3_33
  · exact lpChunk42_3_34
  · exact lpChunk42_3_35
  · exact lpChunk42_3_36
  · exact lpChunk42_3_37
  · exact lpChunk42_3_38
  · exact lpChunk42_3_39
  · exact lpChunk42_3_40
  · exact lpChunk42_3_41
  · exact lpChunk42_3_42
  · exact lpChunk42_3_43
  · exact lpChunk42_3_44
  · exact lpChunk42_3_45
  · exact lpChunk42_3_46
  · exact lpChunk42_3_47
  · exact lpChunk42_3_48
  · exact lpChunk42_3_49
  · exact lpChunk42_3_50
  · exact lpChunk42_3_51
  · exact lpChunk42_3_52
  · exact lpChunk42_3_53
  · exact lpChunk42_3_54
  · exact lpChunk42_3_55
  · exact lpChunk42_3_56
  · exact lpChunk42_3_57
  · exact lpChunk42_3_58
  · exact lpChunk42_3_59
  · exact lpChunk42_3_60
  · exact lpChunk42_3_61
  · exact lpChunk42_3_62
  · exact lpChunk42_3_63
def lpNode42_3 : ShapeUnsat 10 tenOrbitShape42 lpAssume42_3 := .leaf lpCombo42_3
  (lpPass_from_sparse_chunks tenOrbitShape42 (shapeKnown 10 tenOrbitShape42) lpAssume42_3 lpCombo42_3 (fun j => lpChunkClaim42_3[j]!)
    (by decide +kernel) lpAll42_3 (by decide +kernel))

#print axioms lpNode42_3

end UnionClosedBoundary.FiniteMask
