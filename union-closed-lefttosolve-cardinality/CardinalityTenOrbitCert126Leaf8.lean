import CardinalityTenOrbitCert126Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_8 : List ℤ := [-5, -8, -8, -4, -18, -13, -12, -2, -17, -12, -13, -2, -29, -11, -13, 0, -17, -13, -13, -2, -30, -13, -11, 0, -29, -11, -13, 0, -31, -7, -8, 0, -17, -13, -12, -2, -30, -11, -11, 0, -31, -11, -12, 0, -32, -8, -8, 0, -29, -12, -12, 0, -32, -8, -8, 0, -32, -8, -8, 0, -26, -3, -2, 0]
private theorem lpChunk126_8_0 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_8_1 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_2 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_3 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_8_4 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 4 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_8_5 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 5 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_6 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 6 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_8_7 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 7 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_8_8 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 8 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_8_9 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 9 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_8_10 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 10 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_11 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_8_12 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 12 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_8_13 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 13 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_8_14 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 14 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_15 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_16 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 16 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_8_17 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 17 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_18 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 18 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_19 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 19 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_8_20 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 20 = (-30:ℤ) := by decide +kernel
private theorem lpChunk126_8_21 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 21 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_22 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 22 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_8_23 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_24 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 24 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_8_25 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 25 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_8_26 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 26 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_27 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_28 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 28 = (-31:ℤ) := by decide +kernel
private theorem lpChunk126_8_29 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 29 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_8_30 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 30 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_31 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_32 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 32 = (-17:ℤ) := by decide +kernel
private theorem lpChunk126_8_33 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 33 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_8_34 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_8_35 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_8_36 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 36 = (-30:ℤ) := by decide +kernel
private theorem lpChunk126_8_37 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 37 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_8_38 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 38 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_8_39 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_40 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 40 = (-31:ℤ) := by decide +kernel
private theorem lpChunk126_8_41 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 41 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_8_42 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 42 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_8_43 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_44 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 44 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_8_45 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 45 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_46 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 46 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_47 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_48 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 48 = (-29:ℤ) := by decide +kernel
private theorem lpChunk126_8_49 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 49 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_8_50 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 50 = (-12:ℤ) := by decide +kernel
private theorem lpChunk126_8_51 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_52 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 52 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_8_53 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 53 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_54 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 54 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_55 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_56 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 56 = (-32:ℤ) := by decide +kernel
private theorem lpChunk126_8_57 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 57 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_58 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_8_59 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_8_60 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 60 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_8_61 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_8_62 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_8_63 : lpSparseChunkValue tenOrbitShape126 lpCombo126_8 63 = (0:ℤ) := by decide +kernel
private theorem lpAll126_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape126 lpCombo126_8 j.val = lpChunkClaim126_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_8_0
  · exact lpChunk126_8_1
  · exact lpChunk126_8_2
  · exact lpChunk126_8_3
  · exact lpChunk126_8_4
  · exact lpChunk126_8_5
  · exact lpChunk126_8_6
  · exact lpChunk126_8_7
  · exact lpChunk126_8_8
  · exact lpChunk126_8_9
  · exact lpChunk126_8_10
  · exact lpChunk126_8_11
  · exact lpChunk126_8_12
  · exact lpChunk126_8_13
  · exact lpChunk126_8_14
  · exact lpChunk126_8_15
  · exact lpChunk126_8_16
  · exact lpChunk126_8_17
  · exact lpChunk126_8_18
  · exact lpChunk126_8_19
  · exact lpChunk126_8_20
  · exact lpChunk126_8_21
  · exact lpChunk126_8_22
  · exact lpChunk126_8_23
  · exact lpChunk126_8_24
  · exact lpChunk126_8_25
  · exact lpChunk126_8_26
  · exact lpChunk126_8_27
  · exact lpChunk126_8_28
  · exact lpChunk126_8_29
  · exact lpChunk126_8_30
  · exact lpChunk126_8_31
  · exact lpChunk126_8_32
  · exact lpChunk126_8_33
  · exact lpChunk126_8_34
  · exact lpChunk126_8_35
  · exact lpChunk126_8_36
  · exact lpChunk126_8_37
  · exact lpChunk126_8_38
  · exact lpChunk126_8_39
  · exact lpChunk126_8_40
  · exact lpChunk126_8_41
  · exact lpChunk126_8_42
  · exact lpChunk126_8_43
  · exact lpChunk126_8_44
  · exact lpChunk126_8_45
  · exact lpChunk126_8_46
  · exact lpChunk126_8_47
  · exact lpChunk126_8_48
  · exact lpChunk126_8_49
  · exact lpChunk126_8_50
  · exact lpChunk126_8_51
  · exact lpChunk126_8_52
  · exact lpChunk126_8_53
  · exact lpChunk126_8_54
  · exact lpChunk126_8_55
  · exact lpChunk126_8_56
  · exact lpChunk126_8_57
  · exact lpChunk126_8_58
  · exact lpChunk126_8_59
  · exact lpChunk126_8_60
  · exact lpChunk126_8_61
  · exact lpChunk126_8_62
  · exact lpChunk126_8_63
def lpNode126_8 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_8 := .leaf lpCombo126_8
  (lpPass_from_sparse_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_8 lpCombo126_8 (fun j => lpChunkClaim126_8[j]!)
    (by decide +kernel) lpAll126_8 (by decide +kernel))

#print axioms lpNode126_8

end UnionClosedBoundary.FiniteMask
