import CardinalityTenOrbitCert31Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim31_5 : List ℤ := [-14, 0, -1, 0, -51, 0, -14, -8, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -31, 0, 0, 0, -84, 0, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
private theorem lpChunk31_5_0 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 0 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_5_1 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_2 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_5_3 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_4 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 4 = (-51:ℤ) := by decide +kernel
private theorem lpChunk31_5_5 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_6 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 6 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_5_7 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 7 = (-8:ℤ) := by decide +kernel
private theorem lpChunk31_5_8 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_9 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_10 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_11 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_12 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_13 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_14 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_15 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_16 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_5_17 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_18 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_19 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_20 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk31_5_21 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_22 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_23 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_24 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_25 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_26 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_27 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_28 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_29 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_30 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_31 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_32 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 32 = (-31:ℤ) := by decide +kernel
private theorem lpChunk31_5_33 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_34 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_35 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_36 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 36 = (-84:ℤ) := by decide +kernel
private theorem lpChunk31_5_37 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_38 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk31_5_39 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_5_40 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_41 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_42 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_43 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_44 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_45 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_46 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_47 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_48 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk31_5_49 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_50 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_51 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_52 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 52 = (-8:ℤ) := by decide +kernel
private theorem lpChunk31_5_53 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_54 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_55 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_56 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_57 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_58 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_59 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_60 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_5_61 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_62 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_5_63 : lpSparseChunkValue tenOrbitShape31 lpCombo31_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll31_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape31 lpCombo31_5 j.val = lpChunkClaim31_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk31_5_0
  · exact lpChunk31_5_1
  · exact lpChunk31_5_2
  · exact lpChunk31_5_3
  · exact lpChunk31_5_4
  · exact lpChunk31_5_5
  · exact lpChunk31_5_6
  · exact lpChunk31_5_7
  · exact lpChunk31_5_8
  · exact lpChunk31_5_9
  · exact lpChunk31_5_10
  · exact lpChunk31_5_11
  · exact lpChunk31_5_12
  · exact lpChunk31_5_13
  · exact lpChunk31_5_14
  · exact lpChunk31_5_15
  · exact lpChunk31_5_16
  · exact lpChunk31_5_17
  · exact lpChunk31_5_18
  · exact lpChunk31_5_19
  · exact lpChunk31_5_20
  · exact lpChunk31_5_21
  · exact lpChunk31_5_22
  · exact lpChunk31_5_23
  · exact lpChunk31_5_24
  · exact lpChunk31_5_25
  · exact lpChunk31_5_26
  · exact lpChunk31_5_27
  · exact lpChunk31_5_28
  · exact lpChunk31_5_29
  · exact lpChunk31_5_30
  · exact lpChunk31_5_31
  · exact lpChunk31_5_32
  · exact lpChunk31_5_33
  · exact lpChunk31_5_34
  · exact lpChunk31_5_35
  · exact lpChunk31_5_36
  · exact lpChunk31_5_37
  · exact lpChunk31_5_38
  · exact lpChunk31_5_39
  · exact lpChunk31_5_40
  · exact lpChunk31_5_41
  · exact lpChunk31_5_42
  · exact lpChunk31_5_43
  · exact lpChunk31_5_44
  · exact lpChunk31_5_45
  · exact lpChunk31_5_46
  · exact lpChunk31_5_47
  · exact lpChunk31_5_48
  · exact lpChunk31_5_49
  · exact lpChunk31_5_50
  · exact lpChunk31_5_51
  · exact lpChunk31_5_52
  · exact lpChunk31_5_53
  · exact lpChunk31_5_54
  · exact lpChunk31_5_55
  · exact lpChunk31_5_56
  · exact lpChunk31_5_57
  · exact lpChunk31_5_58
  · exact lpChunk31_5_59
  · exact lpChunk31_5_60
  · exact lpChunk31_5_61
  · exact lpChunk31_5_62
  · exact lpChunk31_5_63
def lpNode31_5 : ShapeUnsat 10 tenOrbitShape31 lpAssume31_5 := .leaf lpCombo31_5
  (lpPass_from_sparse_chunks tenOrbitShape31 (shapeKnown 10 tenOrbitShape31) lpAssume31_5 lpCombo31_5 (fun j => lpChunkClaim31_5[j]!)
    (by decide +kernel) lpAll31_5 (by decide +kernel))

#print axioms lpNode31_5

end UnionClosedBoundary.FiniteMask
