import CardinalityTenOrbitCert31Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim31_4 : List ℤ := [0, 0, -9, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, -45, 0, -1, 0, -24, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -27, 0, 0, 0, -2, -6, -1, 0, -4, 0, 0, 0, -6, -29]
private theorem lpChunk31_4_0 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_1 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_2 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 2 = (-9:ℤ) := by decide +kernel
private theorem lpChunk31_4_3 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_4 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_5 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_6 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_4_7 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 7 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_4_8 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_9 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_10 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_11 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_12 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_13 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_14 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_15 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_16 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 16 = (-9:ℤ) := by decide +kernel
private theorem lpChunk31_4_17 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_18 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 18 = (-45:ℤ) := by decide +kernel
private theorem lpChunk31_4_19 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_20 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_4_21 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_22 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 22 = (-24:ℤ) := by decide +kernel
private theorem lpChunk31_4_23 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk31_4_24 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_25 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_26 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_27 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_28 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_29 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_30 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_31 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_32 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_33 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_34 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk31_4_35 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_36 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_37 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_38 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_39 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_40 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_41 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_42 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_43 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_44 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_45 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_46 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_47 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_48 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_4_49 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_50 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 50 = (-27:ℤ) := by decide +kernel
private theorem lpChunk31_4_51 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_52 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_53 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_54 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk31_4_55 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk31_4_56 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk31_4_57 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_58 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 58 = (-4:ℤ) := by decide +kernel
private theorem lpChunk31_4_59 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_60 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_61 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk31_4_62 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk31_4_63 : lpSparseChunkValue tenOrbitShape31 lpCombo31_4 63 = (-29:ℤ) := by decide +kernel
private theorem lpAll31_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape31 lpCombo31_4 j.val = lpChunkClaim31_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk31_4_0
  · exact lpChunk31_4_1
  · exact lpChunk31_4_2
  · exact lpChunk31_4_3
  · exact lpChunk31_4_4
  · exact lpChunk31_4_5
  · exact lpChunk31_4_6
  · exact lpChunk31_4_7
  · exact lpChunk31_4_8
  · exact lpChunk31_4_9
  · exact lpChunk31_4_10
  · exact lpChunk31_4_11
  · exact lpChunk31_4_12
  · exact lpChunk31_4_13
  · exact lpChunk31_4_14
  · exact lpChunk31_4_15
  · exact lpChunk31_4_16
  · exact lpChunk31_4_17
  · exact lpChunk31_4_18
  · exact lpChunk31_4_19
  · exact lpChunk31_4_20
  · exact lpChunk31_4_21
  · exact lpChunk31_4_22
  · exact lpChunk31_4_23
  · exact lpChunk31_4_24
  · exact lpChunk31_4_25
  · exact lpChunk31_4_26
  · exact lpChunk31_4_27
  · exact lpChunk31_4_28
  · exact lpChunk31_4_29
  · exact lpChunk31_4_30
  · exact lpChunk31_4_31
  · exact lpChunk31_4_32
  · exact lpChunk31_4_33
  · exact lpChunk31_4_34
  · exact lpChunk31_4_35
  · exact lpChunk31_4_36
  · exact lpChunk31_4_37
  · exact lpChunk31_4_38
  · exact lpChunk31_4_39
  · exact lpChunk31_4_40
  · exact lpChunk31_4_41
  · exact lpChunk31_4_42
  · exact lpChunk31_4_43
  · exact lpChunk31_4_44
  · exact lpChunk31_4_45
  · exact lpChunk31_4_46
  · exact lpChunk31_4_47
  · exact lpChunk31_4_48
  · exact lpChunk31_4_49
  · exact lpChunk31_4_50
  · exact lpChunk31_4_51
  · exact lpChunk31_4_52
  · exact lpChunk31_4_53
  · exact lpChunk31_4_54
  · exact lpChunk31_4_55
  · exact lpChunk31_4_56
  · exact lpChunk31_4_57
  · exact lpChunk31_4_58
  · exact lpChunk31_4_59
  · exact lpChunk31_4_60
  · exact lpChunk31_4_61
  · exact lpChunk31_4_62
  · exact lpChunk31_4_63
def lpNode31_4 : ShapeUnsat 10 tenOrbitShape31 lpAssume31_4 := .leaf lpCombo31_4
  (lpPass_from_sparse_chunks tenOrbitShape31 (shapeKnown 10 tenOrbitShape31) lpAssume31_4 lpCombo31_4 (fun j => lpChunkClaim31_4[j]!)
    (by decide +kernel) lpAll31_4 (by decide +kernel))

#print axioms lpNode31_4

end UnionClosedBoundary.FiniteMask
