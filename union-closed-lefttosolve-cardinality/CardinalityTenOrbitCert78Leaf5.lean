import CardinalityTenOrbitCert78Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim78_5 : List ℤ := [0, 0, -8, 0, -8, 0, -33, 0, 0, 0, -7, 0, -7, 0, -29, 0, 0, 0, -7, 0, -7, 0, -31, 0, 0, 0, -2, 0, -2, 0, -22, 0, 0, 0, -7, 0, -7, 0, -29, 0, 0, 0, -2, 0, -2, 0, -18, 0, 0, 0, -3, 0, -2, 0, -20, 0, 0, 0, 0, 0, 0, 0, -6, -16]
private theorem lpChunk78_5_0 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_1 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_2 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk78_5_3 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_4 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk78_5_5 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_6 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 6 = (-33:ℤ) := by decide +kernel
private theorem lpChunk78_5_7 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_8 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_9 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_10 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 10 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_5_11 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_12 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 12 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_5_13 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_14 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 14 = (-29:ℤ) := by decide +kernel
private theorem lpChunk78_5_15 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_16 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_17 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_18 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 18 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_5_19 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_20 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 20 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_5_21 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_22 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 22 = (-31:ℤ) := by decide +kernel
private theorem lpChunk78_5_23 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_24 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_25 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_26 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk78_5_27 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_28 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk78_5_29 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_30 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 30 = (-22:ℤ) := by decide +kernel
private theorem lpChunk78_5_31 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_32 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_33 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_34 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 34 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_5_35 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_36 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 36 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_5_37 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_38 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 38 = (-29:ℤ) := by decide +kernel
private theorem lpChunk78_5_39 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_40 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_41 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_42 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk78_5_43 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_44 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk78_5_45 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_46 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 46 = (-18:ℤ) := by decide +kernel
private theorem lpChunk78_5_47 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_48 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_49 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_50 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk78_5_51 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_52 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk78_5_53 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_54 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 54 = (-20:ℤ) := by decide +kernel
private theorem lpChunk78_5_55 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_56 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_57 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_58 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_59 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_60 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_61 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_5_62 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk78_5_63 : lpSparseChunkValue tenOrbitShape78 lpCombo78_5 63 = (-16:ℤ) := by decide +kernel
private theorem lpAll78_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape78 lpCombo78_5 j.val = lpChunkClaim78_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk78_5_0
  · exact lpChunk78_5_1
  · exact lpChunk78_5_2
  · exact lpChunk78_5_3
  · exact lpChunk78_5_4
  · exact lpChunk78_5_5
  · exact lpChunk78_5_6
  · exact lpChunk78_5_7
  · exact lpChunk78_5_8
  · exact lpChunk78_5_9
  · exact lpChunk78_5_10
  · exact lpChunk78_5_11
  · exact lpChunk78_5_12
  · exact lpChunk78_5_13
  · exact lpChunk78_5_14
  · exact lpChunk78_5_15
  · exact lpChunk78_5_16
  · exact lpChunk78_5_17
  · exact lpChunk78_5_18
  · exact lpChunk78_5_19
  · exact lpChunk78_5_20
  · exact lpChunk78_5_21
  · exact lpChunk78_5_22
  · exact lpChunk78_5_23
  · exact lpChunk78_5_24
  · exact lpChunk78_5_25
  · exact lpChunk78_5_26
  · exact lpChunk78_5_27
  · exact lpChunk78_5_28
  · exact lpChunk78_5_29
  · exact lpChunk78_5_30
  · exact lpChunk78_5_31
  · exact lpChunk78_5_32
  · exact lpChunk78_5_33
  · exact lpChunk78_5_34
  · exact lpChunk78_5_35
  · exact lpChunk78_5_36
  · exact lpChunk78_5_37
  · exact lpChunk78_5_38
  · exact lpChunk78_5_39
  · exact lpChunk78_5_40
  · exact lpChunk78_5_41
  · exact lpChunk78_5_42
  · exact lpChunk78_5_43
  · exact lpChunk78_5_44
  · exact lpChunk78_5_45
  · exact lpChunk78_5_46
  · exact lpChunk78_5_47
  · exact lpChunk78_5_48
  · exact lpChunk78_5_49
  · exact lpChunk78_5_50
  · exact lpChunk78_5_51
  · exact lpChunk78_5_52
  · exact lpChunk78_5_53
  · exact lpChunk78_5_54
  · exact lpChunk78_5_55
  · exact lpChunk78_5_56
  · exact lpChunk78_5_57
  · exact lpChunk78_5_58
  · exact lpChunk78_5_59
  · exact lpChunk78_5_60
  · exact lpChunk78_5_61
  · exact lpChunk78_5_62
  · exact lpChunk78_5_63
def lpNode78_5 : ShapeUnsat 10 tenOrbitShape78 lpAssume78_5 := .leaf lpCombo78_5
  (lpPass_from_sparse_chunks tenOrbitShape78 (shapeKnown 10 tenOrbitShape78) lpAssume78_5 lpCombo78_5 (fun j => lpChunkClaim78_5[j]!)
    (by decide +kernel) lpAll78_5 (by decide +kernel))

#print axioms lpNode78_5

end UnionClosedBoundary.FiniteMask
