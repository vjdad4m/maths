import CardinalityTenOrbitCert31Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim31_3 : List ℤ := [-17, 0, -23, 0, -23, 0, -14, -18, 0, 0, 0, 0, 0, 0, 0, 0, -23, 0, -14, 0, -14, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -23, 0, -14, 0, -14, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, -14, 0, -1, 0, -2, 0, 0, 0, -17, 0, -1, 0, -1, 0, 0, 0]
private theorem lpChunk31_3_0 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 0 = (-17:ℤ) := by decide +kernel
private theorem lpChunk31_3_1 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_2 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 2 = (-23:ℤ) := by decide +kernel
private theorem lpChunk31_3_3 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_4 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 4 = (-23:ℤ) := by decide +kernel
private theorem lpChunk31_3_5 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_6 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 6 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_3_7 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 7 = (-18:ℤ) := by decide +kernel
private theorem lpChunk31_3_8 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_9 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_10 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_11 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_12 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_13 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_14 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_15 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_16 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 16 = (-23:ℤ) := by decide +kernel
private theorem lpChunk31_3_17 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_18 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 18 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_3_19 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_20 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_3_21 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_22 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_3_23 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_3_24 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_25 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_26 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_27 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_28 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_29 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_30 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_31 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_32 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 32 = (-23:ℤ) := by decide +kernel
private theorem lpChunk31_3_33 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_34 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 34 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_3_35 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_36 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 36 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_3_37 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_38 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 38 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_3_39 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk31_3_40 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_41 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_42 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_43 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_44 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_45 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_46 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_47 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_48 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 48 = (-14:ℤ) := by decide +kernel
private theorem lpChunk31_3_49 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_50 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_3_51 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_52 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk31_3_53 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_54 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_55 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_56 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 56 = (-17:ℤ) := by decide +kernel
private theorem lpChunk31_3_57 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_58 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_3_59 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_60 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_3_61 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_62 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_3_63 : lpSparseChunkValue tenOrbitShape31 lpCombo31_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll31_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape31 lpCombo31_3 j.val = lpChunkClaim31_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk31_3_0
  · exact lpChunk31_3_1
  · exact lpChunk31_3_2
  · exact lpChunk31_3_3
  · exact lpChunk31_3_4
  · exact lpChunk31_3_5
  · exact lpChunk31_3_6
  · exact lpChunk31_3_7
  · exact lpChunk31_3_8
  · exact lpChunk31_3_9
  · exact lpChunk31_3_10
  · exact lpChunk31_3_11
  · exact lpChunk31_3_12
  · exact lpChunk31_3_13
  · exact lpChunk31_3_14
  · exact lpChunk31_3_15
  · exact lpChunk31_3_16
  · exact lpChunk31_3_17
  · exact lpChunk31_3_18
  · exact lpChunk31_3_19
  · exact lpChunk31_3_20
  · exact lpChunk31_3_21
  · exact lpChunk31_3_22
  · exact lpChunk31_3_23
  · exact lpChunk31_3_24
  · exact lpChunk31_3_25
  · exact lpChunk31_3_26
  · exact lpChunk31_3_27
  · exact lpChunk31_3_28
  · exact lpChunk31_3_29
  · exact lpChunk31_3_30
  · exact lpChunk31_3_31
  · exact lpChunk31_3_32
  · exact lpChunk31_3_33
  · exact lpChunk31_3_34
  · exact lpChunk31_3_35
  · exact lpChunk31_3_36
  · exact lpChunk31_3_37
  · exact lpChunk31_3_38
  · exact lpChunk31_3_39
  · exact lpChunk31_3_40
  · exact lpChunk31_3_41
  · exact lpChunk31_3_42
  · exact lpChunk31_3_43
  · exact lpChunk31_3_44
  · exact lpChunk31_3_45
  · exact lpChunk31_3_46
  · exact lpChunk31_3_47
  · exact lpChunk31_3_48
  · exact lpChunk31_3_49
  · exact lpChunk31_3_50
  · exact lpChunk31_3_51
  · exact lpChunk31_3_52
  · exact lpChunk31_3_53
  · exact lpChunk31_3_54
  · exact lpChunk31_3_55
  · exact lpChunk31_3_56
  · exact lpChunk31_3_57
  · exact lpChunk31_3_58
  · exact lpChunk31_3_59
  · exact lpChunk31_3_60
  · exact lpChunk31_3_61
  · exact lpChunk31_3_62
  · exact lpChunk31_3_63
def lpNode31_3 : ShapeUnsat 10 tenOrbitShape31 lpAssume31_3 := .leaf lpCombo31_3
  (lpPass_from_sparse_chunks tenOrbitShape31 (shapeKnown 10 tenOrbitShape31) lpAssume31_3 lpCombo31_3 (fun j => lpChunkClaim31_3[j]!)
    (by decide +kernel) lpAll31_3 (by decide +kernel))

#print axioms lpNode31_3

end UnionClosedBoundary.FiniteMask
