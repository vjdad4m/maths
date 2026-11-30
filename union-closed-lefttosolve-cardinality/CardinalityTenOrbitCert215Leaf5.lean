import CardinalityTenOrbitCert215Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim215_5 : List ℤ := [-1, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -4, -2, 0, 0, -14, -5, 0, 0, -5, -1, 0, 0, -11, -2, 0, 0, -4, -2, 0, 0, -14, -5, 0, 0, -4, -1, 0, 0, -8, -2, 0, 0, -15, -6, 0, 0, -26, -8, 0, 0, -14, -4, 0, 0, -21, -6, -14, 0]
private theorem lpChunk215_5_0 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_5_1 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_2 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_3 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_4 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_5_5 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_5_6 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_7 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_8 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_9 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_10 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_11 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_12 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_5_13 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_14 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_15 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_16 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_5_17 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_5_18 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_19 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_20 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_5_21 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk215_5_22 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_23 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_24 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 24 = (-5:ℤ) := by decide +kernel
private theorem lpChunk215_5_25 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_5_26 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_27 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_28 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 28 = (-11:ℤ) := by decide +kernel
private theorem lpChunk215_5_29 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_5_30 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_31 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_32 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 32 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_5_33 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_5_34 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_35 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_36 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 36 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_5_37 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 37 = (-5:ℤ) := by decide +kernel
private theorem lpChunk215_5_38 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_39 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_40 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_5_41 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 41 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_5_42 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_43 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_44 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 44 = (-8:ℤ) := by decide +kernel
private theorem lpChunk215_5_45 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_5_46 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_47 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_48 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 48 = (-15:ℤ) := by decide +kernel
private theorem lpChunk215_5_49 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 49 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_5_50 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_51 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_52 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 52 = (-26:ℤ) := by decide +kernel
private theorem lpChunk215_5_53 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 53 = (-8:ℤ) := by decide +kernel
private theorem lpChunk215_5_54 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_55 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_56 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 56 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_5_57 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_5_58 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_59 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_5_60 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 60 = (-21:ℤ) := by decide +kernel
private theorem lpChunk215_5_61 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_5_62 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_5_63 : lpSparseChunkValue tenOrbitShape215 lpCombo215_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll215_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape215 lpCombo215_5 j.val = lpChunkClaim215_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk215_5_0
  · exact lpChunk215_5_1
  · exact lpChunk215_5_2
  · exact lpChunk215_5_3
  · exact lpChunk215_5_4
  · exact lpChunk215_5_5
  · exact lpChunk215_5_6
  · exact lpChunk215_5_7
  · exact lpChunk215_5_8
  · exact lpChunk215_5_9
  · exact lpChunk215_5_10
  · exact lpChunk215_5_11
  · exact lpChunk215_5_12
  · exact lpChunk215_5_13
  · exact lpChunk215_5_14
  · exact lpChunk215_5_15
  · exact lpChunk215_5_16
  · exact lpChunk215_5_17
  · exact lpChunk215_5_18
  · exact lpChunk215_5_19
  · exact lpChunk215_5_20
  · exact lpChunk215_5_21
  · exact lpChunk215_5_22
  · exact lpChunk215_5_23
  · exact lpChunk215_5_24
  · exact lpChunk215_5_25
  · exact lpChunk215_5_26
  · exact lpChunk215_5_27
  · exact lpChunk215_5_28
  · exact lpChunk215_5_29
  · exact lpChunk215_5_30
  · exact lpChunk215_5_31
  · exact lpChunk215_5_32
  · exact lpChunk215_5_33
  · exact lpChunk215_5_34
  · exact lpChunk215_5_35
  · exact lpChunk215_5_36
  · exact lpChunk215_5_37
  · exact lpChunk215_5_38
  · exact lpChunk215_5_39
  · exact lpChunk215_5_40
  · exact lpChunk215_5_41
  · exact lpChunk215_5_42
  · exact lpChunk215_5_43
  · exact lpChunk215_5_44
  · exact lpChunk215_5_45
  · exact lpChunk215_5_46
  · exact lpChunk215_5_47
  · exact lpChunk215_5_48
  · exact lpChunk215_5_49
  · exact lpChunk215_5_50
  · exact lpChunk215_5_51
  · exact lpChunk215_5_52
  · exact lpChunk215_5_53
  · exact lpChunk215_5_54
  · exact lpChunk215_5_55
  · exact lpChunk215_5_56
  · exact lpChunk215_5_57
  · exact lpChunk215_5_58
  · exact lpChunk215_5_59
  · exact lpChunk215_5_60
  · exact lpChunk215_5_61
  · exact lpChunk215_5_62
  · exact lpChunk215_5_63
def lpNode215_5 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_5 := .leaf lpCombo215_5
  (lpPass_from_sparse_chunks tenOrbitShape215 (shapeKnown 10 tenOrbitShape215) lpAssume215_5 lpCombo215_5 (fun j => lpChunkClaim215_5[j]!)
    (by decide +kernel) lpAll215_5 (by decide +kernel))

#print axioms lpNode215_5

end UnionClosedBoundary.FiniteMask
