import CardinalityTenOrbitCert126Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_6 : List ℤ := [-2, -21, -4, -28, -5, -28, -6, -17, -5, -29, -6, -17, -6, -17, -3, -4, -5, -28, -7, -17, -6, -17, -3, -4, -7, -16, -3, -4, -3, -4, 0, -1, -4, -29, -7, -17, -6, -17, -3, -4, -6, -17, -3, -4, -3, -4, 0, -1, -6, -17, -3, -4, -3, -4, 0, -1, -3, -4, 0, -1, 0, -1, 0, 0]
private theorem lpChunk126_6_0 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_6_1 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 1 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_6_2 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_3 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 3 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_6_4 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 4 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_6_5 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 5 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_6_6 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_7 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 7 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_8 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 8 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_6_9 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 9 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_6_10 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_11 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 11 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_12 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_13 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 13 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_14 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 14 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_15 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 15 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_16 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 16 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_6_17 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 17 = (-28:ℤ) := by decide +kernel
private theorem lpChunk126_6_18 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 18 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_6_19 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 19 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_20 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_21 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 21 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_22 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 22 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_23 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_24 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 24 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_6_25 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 25 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_6_26 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 26 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_27 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 27 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_28 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 28 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_29 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 29 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_30 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_6_31 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 31 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_6_32 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 32 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_33 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 33 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_6_34 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 34 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_6_35 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 35 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_36 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 36 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_37 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 37 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_38 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_39 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 39 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_40 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_41 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 41 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_42 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_43 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_44 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 44 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_45 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 45 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_46 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_6_47 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 47 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_6_48 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 48 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_6_49 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 49 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_6_50 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_51 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 51 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_52 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 52 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_53 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_54 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_6_55 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 55 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_6_56 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_6_57 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_6_58 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_6_59 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 59 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_6_60 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_6_61 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 61 = (-1:ℤ) := by decide +kernel
private theorem lpChunk126_6_62 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_6_63 : lpSparseChunkValue tenOrbitShape126 lpCombo126_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape126 lpCombo126_6 j.val = lpChunkClaim126_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_6_0
  · exact lpChunk126_6_1
  · exact lpChunk126_6_2
  · exact lpChunk126_6_3
  · exact lpChunk126_6_4
  · exact lpChunk126_6_5
  · exact lpChunk126_6_6
  · exact lpChunk126_6_7
  · exact lpChunk126_6_8
  · exact lpChunk126_6_9
  · exact lpChunk126_6_10
  · exact lpChunk126_6_11
  · exact lpChunk126_6_12
  · exact lpChunk126_6_13
  · exact lpChunk126_6_14
  · exact lpChunk126_6_15
  · exact lpChunk126_6_16
  · exact lpChunk126_6_17
  · exact lpChunk126_6_18
  · exact lpChunk126_6_19
  · exact lpChunk126_6_20
  · exact lpChunk126_6_21
  · exact lpChunk126_6_22
  · exact lpChunk126_6_23
  · exact lpChunk126_6_24
  · exact lpChunk126_6_25
  · exact lpChunk126_6_26
  · exact lpChunk126_6_27
  · exact lpChunk126_6_28
  · exact lpChunk126_6_29
  · exact lpChunk126_6_30
  · exact lpChunk126_6_31
  · exact lpChunk126_6_32
  · exact lpChunk126_6_33
  · exact lpChunk126_6_34
  · exact lpChunk126_6_35
  · exact lpChunk126_6_36
  · exact lpChunk126_6_37
  · exact lpChunk126_6_38
  · exact lpChunk126_6_39
  · exact lpChunk126_6_40
  · exact lpChunk126_6_41
  · exact lpChunk126_6_42
  · exact lpChunk126_6_43
  · exact lpChunk126_6_44
  · exact lpChunk126_6_45
  · exact lpChunk126_6_46
  · exact lpChunk126_6_47
  · exact lpChunk126_6_48
  · exact lpChunk126_6_49
  · exact lpChunk126_6_50
  · exact lpChunk126_6_51
  · exact lpChunk126_6_52
  · exact lpChunk126_6_53
  · exact lpChunk126_6_54
  · exact lpChunk126_6_55
  · exact lpChunk126_6_56
  · exact lpChunk126_6_57
  · exact lpChunk126_6_58
  · exact lpChunk126_6_59
  · exact lpChunk126_6_60
  · exact lpChunk126_6_61
  · exact lpChunk126_6_62
  · exact lpChunk126_6_63
def lpNode126_6 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_6 := .leaf lpCombo126_6
  (lpPass_from_sparse_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_6 lpCombo126_6 (fun j => lpChunkClaim126_6[j]!)
    (by decide +kernel) lpAll126_6 (by decide +kernel))

#print axioms lpNode126_6

end UnionClosedBoundary.FiniteMask
