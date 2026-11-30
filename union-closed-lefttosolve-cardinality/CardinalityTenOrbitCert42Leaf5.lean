import CardinalityTenOrbitCert42Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim42_5 : List ℤ := [-6, 0, 0, 0, -22, 0, 0, 0, -24, 0, 0, 0, -30, 0, 0, 0, -8, 0, 0, 0, -20, 0, 0, 0, -22, 0, 0, 0, -18, 0, 0, 0, -8, 0, 0, 0, -22, 0, 0, 0, -21, 0, 0, 0, -17, 0, 0, 0, -8, 0, 0, 0, -13, 0, 0, 0, -13, 0, 0, 0, -7, 0, 0, -6]
private theorem lpChunk42_5_0 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk42_5_1 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_2 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_3 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_4 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 4 = (-22:ℤ) := by decide +kernel
private theorem lpChunk42_5_5 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_6 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_7 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_8 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 8 = (-24:ℤ) := by decide +kernel
private theorem lpChunk42_5_9 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_10 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_11 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_12 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 12 = (-30:ℤ) := by decide +kernel
private theorem lpChunk42_5_13 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_14 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_15 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_16 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 16 = (-8:ℤ) := by decide +kernel
private theorem lpChunk42_5_17 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_18 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_19 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_20 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 20 = (-20:ℤ) := by decide +kernel
private theorem lpChunk42_5_21 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_22 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_23 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_24 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 24 = (-22:ℤ) := by decide +kernel
private theorem lpChunk42_5_25 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_26 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_27 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_28 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 28 = (-18:ℤ) := by decide +kernel
private theorem lpChunk42_5_29 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_30 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_31 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_32 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk42_5_33 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_34 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_35 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_36 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 36 = (-22:ℤ) := by decide +kernel
private theorem lpChunk42_5_37 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_38 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_39 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_40 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 40 = (-21:ℤ) := by decide +kernel
private theorem lpChunk42_5_41 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_42 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_43 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_44 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk42_5_45 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_46 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_47 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_48 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 48 = (-8:ℤ) := by decide +kernel
private theorem lpChunk42_5_49 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_50 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_51 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_52 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 52 = (-13:ℤ) := by decide +kernel
private theorem lpChunk42_5_53 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_54 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_55 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_56 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 56 = (-13:ℤ) := by decide +kernel
private theorem lpChunk42_5_57 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_58 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_59 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_60 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk42_5_61 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_62 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk42_5_63 : lpSparseChunkValue tenOrbitShape42 lpCombo42_5 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll42_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape42 lpCombo42_5 j.val = lpChunkClaim42_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk42_5_0
  · exact lpChunk42_5_1
  · exact lpChunk42_5_2
  · exact lpChunk42_5_3
  · exact lpChunk42_5_4
  · exact lpChunk42_5_5
  · exact lpChunk42_5_6
  · exact lpChunk42_5_7
  · exact lpChunk42_5_8
  · exact lpChunk42_5_9
  · exact lpChunk42_5_10
  · exact lpChunk42_5_11
  · exact lpChunk42_5_12
  · exact lpChunk42_5_13
  · exact lpChunk42_5_14
  · exact lpChunk42_5_15
  · exact lpChunk42_5_16
  · exact lpChunk42_5_17
  · exact lpChunk42_5_18
  · exact lpChunk42_5_19
  · exact lpChunk42_5_20
  · exact lpChunk42_5_21
  · exact lpChunk42_5_22
  · exact lpChunk42_5_23
  · exact lpChunk42_5_24
  · exact lpChunk42_5_25
  · exact lpChunk42_5_26
  · exact lpChunk42_5_27
  · exact lpChunk42_5_28
  · exact lpChunk42_5_29
  · exact lpChunk42_5_30
  · exact lpChunk42_5_31
  · exact lpChunk42_5_32
  · exact lpChunk42_5_33
  · exact lpChunk42_5_34
  · exact lpChunk42_5_35
  · exact lpChunk42_5_36
  · exact lpChunk42_5_37
  · exact lpChunk42_5_38
  · exact lpChunk42_5_39
  · exact lpChunk42_5_40
  · exact lpChunk42_5_41
  · exact lpChunk42_5_42
  · exact lpChunk42_5_43
  · exact lpChunk42_5_44
  · exact lpChunk42_5_45
  · exact lpChunk42_5_46
  · exact lpChunk42_5_47
  · exact lpChunk42_5_48
  · exact lpChunk42_5_49
  · exact lpChunk42_5_50
  · exact lpChunk42_5_51
  · exact lpChunk42_5_52
  · exact lpChunk42_5_53
  · exact lpChunk42_5_54
  · exact lpChunk42_5_55
  · exact lpChunk42_5_56
  · exact lpChunk42_5_57
  · exact lpChunk42_5_58
  · exact lpChunk42_5_59
  · exact lpChunk42_5_60
  · exact lpChunk42_5_61
  · exact lpChunk42_5_62
  · exact lpChunk42_5_63
def lpNode42_5 : ShapeUnsat 10 tenOrbitShape42 lpAssume42_5 := .leaf lpCombo42_5
  (lpPass_from_sparse_chunks tenOrbitShape42 (shapeKnown 10 tenOrbitShape42) lpAssume42_5 lpCombo42_5 (fun j => lpChunkClaim42_5[j]!)
    (by decide +kernel) lpAll42_5 (by decide +kernel))

#print axioms lpNode42_5

end UnionClosedBoundary.FiniteMask
