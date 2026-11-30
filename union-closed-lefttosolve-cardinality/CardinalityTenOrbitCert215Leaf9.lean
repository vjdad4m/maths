import CardinalityTenOrbitCert215Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim215_9 : List ℤ := [0, 0, 0, 0, -3, -2, 0, 0, -3, -2, 0, 0, -21, -11, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, -2, 0, 0, 0, -12, -8, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, -11, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -7, -4, 0, -8]
private theorem lpChunk215_9_0 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_1 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_2 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_3 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_4 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_9_5 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_9_6 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_7 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_8 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_9_9 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_9_10 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_11 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_12 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 12 = (-21:ℤ) := by decide +kernel
private theorem lpChunk215_9_13 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 13 = (-11:ℤ) := by decide +kernel
private theorem lpChunk215_9_14 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_15 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_16 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_17 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_18 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_19 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_20 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_9_21 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_9_22 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_23 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_24 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_9_25 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_26 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_27 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_28 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 28 = (-12:ℤ) := by decide +kernel
private theorem lpChunk215_9_29 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 29 = (-8:ℤ) := by decide +kernel
private theorem lpChunk215_9_30 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_31 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_32 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_33 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_34 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_35 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_36 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_9_37 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_38 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_39 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_40 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_9_41 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_42 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_43 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_44 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk215_9_45 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 45 = (-8:ℤ) := by decide +kernel
private theorem lpChunk215_9_46 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_47 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_48 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_49 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_50 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_51 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_52 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_53 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_54 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_55 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_56 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_57 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_9_58 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_59 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_60 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk215_9_61 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 61 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_9_62 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_9_63 : lpSparseChunkValue tenOrbitShape215 lpCombo215_9 63 = (-8:ℤ) := by decide +kernel
private theorem lpAll215_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape215 lpCombo215_9 j.val = lpChunkClaim215_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk215_9_0
  · exact lpChunk215_9_1
  · exact lpChunk215_9_2
  · exact lpChunk215_9_3
  · exact lpChunk215_9_4
  · exact lpChunk215_9_5
  · exact lpChunk215_9_6
  · exact lpChunk215_9_7
  · exact lpChunk215_9_8
  · exact lpChunk215_9_9
  · exact lpChunk215_9_10
  · exact lpChunk215_9_11
  · exact lpChunk215_9_12
  · exact lpChunk215_9_13
  · exact lpChunk215_9_14
  · exact lpChunk215_9_15
  · exact lpChunk215_9_16
  · exact lpChunk215_9_17
  · exact lpChunk215_9_18
  · exact lpChunk215_9_19
  · exact lpChunk215_9_20
  · exact lpChunk215_9_21
  · exact lpChunk215_9_22
  · exact lpChunk215_9_23
  · exact lpChunk215_9_24
  · exact lpChunk215_9_25
  · exact lpChunk215_9_26
  · exact lpChunk215_9_27
  · exact lpChunk215_9_28
  · exact lpChunk215_9_29
  · exact lpChunk215_9_30
  · exact lpChunk215_9_31
  · exact lpChunk215_9_32
  · exact lpChunk215_9_33
  · exact lpChunk215_9_34
  · exact lpChunk215_9_35
  · exact lpChunk215_9_36
  · exact lpChunk215_9_37
  · exact lpChunk215_9_38
  · exact lpChunk215_9_39
  · exact lpChunk215_9_40
  · exact lpChunk215_9_41
  · exact lpChunk215_9_42
  · exact lpChunk215_9_43
  · exact lpChunk215_9_44
  · exact lpChunk215_9_45
  · exact lpChunk215_9_46
  · exact lpChunk215_9_47
  · exact lpChunk215_9_48
  · exact lpChunk215_9_49
  · exact lpChunk215_9_50
  · exact lpChunk215_9_51
  · exact lpChunk215_9_52
  · exact lpChunk215_9_53
  · exact lpChunk215_9_54
  · exact lpChunk215_9_55
  · exact lpChunk215_9_56
  · exact lpChunk215_9_57
  · exact lpChunk215_9_58
  · exact lpChunk215_9_59
  · exact lpChunk215_9_60
  · exact lpChunk215_9_61
  · exact lpChunk215_9_62
  · exact lpChunk215_9_63
def lpNode215_9 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_9 := .leaf lpCombo215_9
  (lpPass_from_sparse_chunks tenOrbitShape215 (shapeKnown 10 tenOrbitShape215) lpAssume215_9 lpCombo215_9 (fun j => lpChunkClaim215_9[j]!)
    (by decide +kernel) lpAll215_9 (by decide +kernel))

#print axioms lpNode215_9

end UnionClosedBoundary.FiniteMask
