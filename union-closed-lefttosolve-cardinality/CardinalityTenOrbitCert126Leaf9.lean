import CardinalityTenOrbitCert126Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_9 : List ℤ := [-8, -8, -21, -12, -21, -11, -18, -3, -22, -11, -18, -3, -17, -8, -14, 0, -21, -12, -18, -3, -18, -3, -20, 0, -18, -3, -14, 0, -14, 0, -9, 0, -22, -11, -25, -3, -17, -8, -14, 0, -17, -3, -14, 0, -14, 0, -9, 0, -18, -3, -14, 0, -14, 0, -9, 0, -14, 0, -14, 0, -9, 0, -6, 0]
private theorem lpChunk126_9_0 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_9_1 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_9_2 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 2 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_9_3 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 3 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_9_4 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 4 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_9_5 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 5 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_9_6 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 6 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_9_7 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 7 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_8 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 8 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_9_9 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 9 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_9_10 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 10 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_9_11 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 11 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_12 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 12 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_9_13 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 13 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_9_14 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 14 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_15 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_16 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 16 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_9_17 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 17 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_9_18 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 18 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_9_19 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 19 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_20 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 20 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_9_21 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 21 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_22 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 22 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_9_23 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_24 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 24 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_9_25 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_26 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 26 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_27 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_28 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 28 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_29 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_30 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 30 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_9_31 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_32 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 32 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_9_33 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 33 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_9_34 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 34 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_9_35 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_36 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 36 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_9_37 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 37 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_9_38 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 38 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_39 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_40 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 40 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_9_41 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 41 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_42 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 42 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_43 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_44 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 44 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_45 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_46 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 46 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_9_47 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_48 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 48 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_9_49 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_9_50 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_51 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_52 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 52 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_53 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_54 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 54 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_9_55 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_56 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 56 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_57 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_58 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_9_59 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_60 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 60 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_9_61 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_9_62 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_9_63 : lpSparseChunkValue tenOrbitShape126 lpCombo126_9 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape126 lpCombo126_9 j.val = lpChunkClaim126_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_9_0
  · exact lpChunk126_9_1
  · exact lpChunk126_9_2
  · exact lpChunk126_9_3
  · exact lpChunk126_9_4
  · exact lpChunk126_9_5
  · exact lpChunk126_9_6
  · exact lpChunk126_9_7
  · exact lpChunk126_9_8
  · exact lpChunk126_9_9
  · exact lpChunk126_9_10
  · exact lpChunk126_9_11
  · exact lpChunk126_9_12
  · exact lpChunk126_9_13
  · exact lpChunk126_9_14
  · exact lpChunk126_9_15
  · exact lpChunk126_9_16
  · exact lpChunk126_9_17
  · exact lpChunk126_9_18
  · exact lpChunk126_9_19
  · exact lpChunk126_9_20
  · exact lpChunk126_9_21
  · exact lpChunk126_9_22
  · exact lpChunk126_9_23
  · exact lpChunk126_9_24
  · exact lpChunk126_9_25
  · exact lpChunk126_9_26
  · exact lpChunk126_9_27
  · exact lpChunk126_9_28
  · exact lpChunk126_9_29
  · exact lpChunk126_9_30
  · exact lpChunk126_9_31
  · exact lpChunk126_9_32
  · exact lpChunk126_9_33
  · exact lpChunk126_9_34
  · exact lpChunk126_9_35
  · exact lpChunk126_9_36
  · exact lpChunk126_9_37
  · exact lpChunk126_9_38
  · exact lpChunk126_9_39
  · exact lpChunk126_9_40
  · exact lpChunk126_9_41
  · exact lpChunk126_9_42
  · exact lpChunk126_9_43
  · exact lpChunk126_9_44
  · exact lpChunk126_9_45
  · exact lpChunk126_9_46
  · exact lpChunk126_9_47
  · exact lpChunk126_9_48
  · exact lpChunk126_9_49
  · exact lpChunk126_9_50
  · exact lpChunk126_9_51
  · exact lpChunk126_9_52
  · exact lpChunk126_9_53
  · exact lpChunk126_9_54
  · exact lpChunk126_9_55
  · exact lpChunk126_9_56
  · exact lpChunk126_9_57
  · exact lpChunk126_9_58
  · exact lpChunk126_9_59
  · exact lpChunk126_9_60
  · exact lpChunk126_9_61
  · exact lpChunk126_9_62
  · exact lpChunk126_9_63
def lpNode126_9 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_9 := .leaf lpCombo126_9
  (lpPass_from_sparse_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_9 lpCombo126_9 (fun j => lpChunkClaim126_9[j]!)
    (by decide +kernel) lpAll126_9 (by decide +kernel))

#print axioms lpNode126_9

end UnionClosedBoundary.FiniteMask
