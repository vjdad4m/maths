import CardinalityTenOrbitCert78Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim78_3 : List ℤ := [-5, 0, -9, 0, -9, 0, -11, 0, -9, 0, -10, 0, -11, 0, -8, 0, -15, 0, -24, 0, -24, 0, -18, 0, -24, 0, -8, 0, -8, 0, 0, 0, -7, 0, -4, 0, -4, 0, -3, 0, -4, 0, -3, 0, 0, 0, -1, 0, -14, 0, -4, 0, -4, 0, 0, 0, -11, 0, -5, 0, 0, 0, 0, -5]
private theorem lpChunk78_3_0 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk78_3_1 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_2 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 2 = (-9:ℤ) := by decide +kernel
private theorem lpChunk78_3_3 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_4 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk78_3_5 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_6 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 6 = (-11:ℤ) := by decide +kernel
private theorem lpChunk78_3_7 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_8 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 8 = (-9:ℤ) := by decide +kernel
private theorem lpChunk78_3_9 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_10 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk78_3_11 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_12 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 12 = (-11:ℤ) := by decide +kernel
private theorem lpChunk78_3_13 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_14 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk78_3_15 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_16 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 16 = (-15:ℤ) := by decide +kernel
private theorem lpChunk78_3_17 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_18 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 18 = (-24:ℤ) := by decide +kernel
private theorem lpChunk78_3_19 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_20 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 20 = (-24:ℤ) := by decide +kernel
private theorem lpChunk78_3_21 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_22 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 22 = (-18:ℤ) := by decide +kernel
private theorem lpChunk78_3_23 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_24 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 24 = (-24:ℤ) := by decide +kernel
private theorem lpChunk78_3_25 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_26 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk78_3_27 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_28 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 28 = (-8:ℤ) := by decide +kernel
private theorem lpChunk78_3_29 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_30 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_31 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_32 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 32 = (-7:ℤ) := by decide +kernel
private theorem lpChunk78_3_33 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_34 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 34 = (-4:ℤ) := by decide +kernel
private theorem lpChunk78_3_35 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_36 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk78_3_37 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_38 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk78_3_39 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_40 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk78_3_41 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_42 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk78_3_43 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_44 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_45 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_46 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 46 = (-1:ℤ) := by decide +kernel
private theorem lpChunk78_3_47 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_48 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 48 = (-14:ℤ) := by decide +kernel
private theorem lpChunk78_3_49 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_50 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk78_3_51 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_52 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk78_3_53 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_54 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_55 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_56 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 56 = (-11:ℤ) := by decide +kernel
private theorem lpChunk78_3_57 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_58 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk78_3_59 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_60 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_61 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_62 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk78_3_63 : lpSparseChunkValue tenOrbitShape78 lpCombo78_3 63 = (-5:ℤ) := by decide +kernel
private theorem lpAll78_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape78 lpCombo78_3 j.val = lpChunkClaim78_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk78_3_0
  · exact lpChunk78_3_1
  · exact lpChunk78_3_2
  · exact lpChunk78_3_3
  · exact lpChunk78_3_4
  · exact lpChunk78_3_5
  · exact lpChunk78_3_6
  · exact lpChunk78_3_7
  · exact lpChunk78_3_8
  · exact lpChunk78_3_9
  · exact lpChunk78_3_10
  · exact lpChunk78_3_11
  · exact lpChunk78_3_12
  · exact lpChunk78_3_13
  · exact lpChunk78_3_14
  · exact lpChunk78_3_15
  · exact lpChunk78_3_16
  · exact lpChunk78_3_17
  · exact lpChunk78_3_18
  · exact lpChunk78_3_19
  · exact lpChunk78_3_20
  · exact lpChunk78_3_21
  · exact lpChunk78_3_22
  · exact lpChunk78_3_23
  · exact lpChunk78_3_24
  · exact lpChunk78_3_25
  · exact lpChunk78_3_26
  · exact lpChunk78_3_27
  · exact lpChunk78_3_28
  · exact lpChunk78_3_29
  · exact lpChunk78_3_30
  · exact lpChunk78_3_31
  · exact lpChunk78_3_32
  · exact lpChunk78_3_33
  · exact lpChunk78_3_34
  · exact lpChunk78_3_35
  · exact lpChunk78_3_36
  · exact lpChunk78_3_37
  · exact lpChunk78_3_38
  · exact lpChunk78_3_39
  · exact lpChunk78_3_40
  · exact lpChunk78_3_41
  · exact lpChunk78_3_42
  · exact lpChunk78_3_43
  · exact lpChunk78_3_44
  · exact lpChunk78_3_45
  · exact lpChunk78_3_46
  · exact lpChunk78_3_47
  · exact lpChunk78_3_48
  · exact lpChunk78_3_49
  · exact lpChunk78_3_50
  · exact lpChunk78_3_51
  · exact lpChunk78_3_52
  · exact lpChunk78_3_53
  · exact lpChunk78_3_54
  · exact lpChunk78_3_55
  · exact lpChunk78_3_56
  · exact lpChunk78_3_57
  · exact lpChunk78_3_58
  · exact lpChunk78_3_59
  · exact lpChunk78_3_60
  · exact lpChunk78_3_61
  · exact lpChunk78_3_62
  · exact lpChunk78_3_63
def lpNode78_3 : ShapeUnsat 10 tenOrbitShape78 lpAssume78_3 := .leaf lpCombo78_3
  (lpPass_from_sparse_chunks tenOrbitShape78 (shapeKnown 10 tenOrbitShape78) lpAssume78_3 lpCombo78_3 (fun j => lpChunkClaim78_3[j]!)
    (by decide +kernel) lpAll78_3 (by decide +kernel))

#print axioms lpNode78_3

end UnionClosedBoundary.FiniteMask
