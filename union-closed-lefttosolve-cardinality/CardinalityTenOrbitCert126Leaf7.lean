import CardinalityTenOrbitCert126Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, -4, 0, -1, -1, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, -1, 0, -4, -9, -9, -6, -9, -6, -6, -6, 0, -1, -1, -1, -1, -1, -1, 0, -4, -9, -9, -6, -9, -6, -7, -6, -4, -9, -9, -6, -9, -6, -6, -6, -14, -18, -18, -5, -18, -5, -5, -62]
private theorem lpChunk126_7_0 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_1 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_2 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_3 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_4 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_5 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_6 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_7 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 7 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_7_8 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_9 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_10 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_11 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 11 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_12 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_13 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 13 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_14 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 14 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_15 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_16 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_17 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_18 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_19 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 19 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_20 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_21 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_22 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_23 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_24 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_7_25 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 25 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_26 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 26 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_27 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 27 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_28 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 28 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_29 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 29 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_30 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 30 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_31 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 31 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_32 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_33 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_34 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 34 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_35 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 35 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_36 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_37 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_38 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 38 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_7_39 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_7_40 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_7_41 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 41 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_42 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 42 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_43 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 43 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_44 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 44 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_45 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 45 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_46 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 46 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_7_47 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 47 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_48 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_7_49 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 49 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_50 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 50 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_51 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 51 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_52 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 52 = (-9:ℤ) := by decide +kernel
private theorem lpChunk126_7_53 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 53 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_54 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_55 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_7_56 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 56 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_7_57 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 57 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_7_58 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 58 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_7_59 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_7_60 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 60 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_7_61 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_7_62 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_7_63 : lpSparseChunkValue tenOrbitShape126 lpCombo126_7 63 = (-62:ℤ) := by decide +kernel
private theorem lpAll126_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape126 lpCombo126_7 j.val = lpChunkClaim126_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_7_0
  · exact lpChunk126_7_1
  · exact lpChunk126_7_2
  · exact lpChunk126_7_3
  · exact lpChunk126_7_4
  · exact lpChunk126_7_5
  · exact lpChunk126_7_6
  · exact lpChunk126_7_7
  · exact lpChunk126_7_8
  · exact lpChunk126_7_9
  · exact lpChunk126_7_10
  · exact lpChunk126_7_11
  · exact lpChunk126_7_12
  · exact lpChunk126_7_13
  · exact lpChunk126_7_14
  · exact lpChunk126_7_15
  · exact lpChunk126_7_16
  · exact lpChunk126_7_17
  · exact lpChunk126_7_18
  · exact lpChunk126_7_19
  · exact lpChunk126_7_20
  · exact lpChunk126_7_21
  · exact lpChunk126_7_22
  · exact lpChunk126_7_23
  · exact lpChunk126_7_24
  · exact lpChunk126_7_25
  · exact lpChunk126_7_26
  · exact lpChunk126_7_27
  · exact lpChunk126_7_28
  · exact lpChunk126_7_29
  · exact lpChunk126_7_30
  · exact lpChunk126_7_31
  · exact lpChunk126_7_32
  · exact lpChunk126_7_33
  · exact lpChunk126_7_34
  · exact lpChunk126_7_35
  · exact lpChunk126_7_36
  · exact lpChunk126_7_37
  · exact lpChunk126_7_38
  · exact lpChunk126_7_39
  · exact lpChunk126_7_40
  · exact lpChunk126_7_41
  · exact lpChunk126_7_42
  · exact lpChunk126_7_43
  · exact lpChunk126_7_44
  · exact lpChunk126_7_45
  · exact lpChunk126_7_46
  · exact lpChunk126_7_47
  · exact lpChunk126_7_48
  · exact lpChunk126_7_49
  · exact lpChunk126_7_50
  · exact lpChunk126_7_51
  · exact lpChunk126_7_52
  · exact lpChunk126_7_53
  · exact lpChunk126_7_54
  · exact lpChunk126_7_55
  · exact lpChunk126_7_56
  · exact lpChunk126_7_57
  · exact lpChunk126_7_58
  · exact lpChunk126_7_59
  · exact lpChunk126_7_60
  · exact lpChunk126_7_61
  · exact lpChunk126_7_62
  · exact lpChunk126_7_63
def lpNode126_7 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_7 := .leaf lpCombo126_7
  (lpPass_from_sparse_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_7 lpCombo126_7 (fun j => lpChunkClaim126_7[j]!)
    (by decide +kernel) lpAll126_7 (by decide +kernel))

#print axioms lpNode126_7

end UnionClosedBoundary.FiniteMask
