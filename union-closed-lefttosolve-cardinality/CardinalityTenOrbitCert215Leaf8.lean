import CardinalityTenOrbitCert215Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim215_8 : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, -20, 0, 0, -4, -3, 0, 0, -8, -6, 0, 0, 0, 0, 0, 0, -10, -20, 0, 0, -4, -3, 0, 0, -8, -6, 0, 0, 0, 0, 0, 0, -41, -43, 0, 0, -27, -18, 0, 0, -33, -12, 0, 0, -7, -3, -4, 0]
private theorem lpChunk215_8_0 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_8_1 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_2 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_3 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_4 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_5 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_6 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_7 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_8 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_9 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_10 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_11 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_12 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_13 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_14 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_15 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_16 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 16 = (-10:ℤ) := by decide +kernel
private theorem lpChunk215_8_17 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 17 = (-20:ℤ) := by decide +kernel
private theorem lpChunk215_8_18 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_19 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_20 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_8_21 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 21 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_8_22 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_23 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_24 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 24 = (-8:ℤ) := by decide +kernel
private theorem lpChunk215_8_25 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 25 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_8_26 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_27 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_28 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_29 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_30 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_31 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_32 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 32 = (-10:ℤ) := by decide +kernel
private theorem lpChunk215_8_33 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 33 = (-20:ℤ) := by decide +kernel
private theorem lpChunk215_8_34 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_35 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_36 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_8_37 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_8_38 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_39 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_40 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 40 = (-8:ℤ) := by decide +kernel
private theorem lpChunk215_8_41 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 41 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_8_42 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_43 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_44 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_45 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_46 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_47 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_48 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 48 = (-41:ℤ) := by decide +kernel
private theorem lpChunk215_8_49 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 49 = (-43:ℤ) := by decide +kernel
private theorem lpChunk215_8_50 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_51 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_52 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 52 = (-27:ℤ) := by decide +kernel
private theorem lpChunk215_8_53 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 53 = (-18:ℤ) := by decide +kernel
private theorem lpChunk215_8_54 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_55 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_56 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 56 = (-33:ℤ) := by decide +kernel
private theorem lpChunk215_8_57 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 57 = (-12:ℤ) := by decide +kernel
private theorem lpChunk215_8_58 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_59 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_8_60 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk215_8_61 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_8_62 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_8_63 : lpSparseChunkValue tenOrbitShape215 lpCombo215_8 63 = (0:ℤ) := by decide +kernel
private theorem lpAll215_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape215 lpCombo215_8 j.val = lpChunkClaim215_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk215_8_0
  · exact lpChunk215_8_1
  · exact lpChunk215_8_2
  · exact lpChunk215_8_3
  · exact lpChunk215_8_4
  · exact lpChunk215_8_5
  · exact lpChunk215_8_6
  · exact lpChunk215_8_7
  · exact lpChunk215_8_8
  · exact lpChunk215_8_9
  · exact lpChunk215_8_10
  · exact lpChunk215_8_11
  · exact lpChunk215_8_12
  · exact lpChunk215_8_13
  · exact lpChunk215_8_14
  · exact lpChunk215_8_15
  · exact lpChunk215_8_16
  · exact lpChunk215_8_17
  · exact lpChunk215_8_18
  · exact lpChunk215_8_19
  · exact lpChunk215_8_20
  · exact lpChunk215_8_21
  · exact lpChunk215_8_22
  · exact lpChunk215_8_23
  · exact lpChunk215_8_24
  · exact lpChunk215_8_25
  · exact lpChunk215_8_26
  · exact lpChunk215_8_27
  · exact lpChunk215_8_28
  · exact lpChunk215_8_29
  · exact lpChunk215_8_30
  · exact lpChunk215_8_31
  · exact lpChunk215_8_32
  · exact lpChunk215_8_33
  · exact lpChunk215_8_34
  · exact lpChunk215_8_35
  · exact lpChunk215_8_36
  · exact lpChunk215_8_37
  · exact lpChunk215_8_38
  · exact lpChunk215_8_39
  · exact lpChunk215_8_40
  · exact lpChunk215_8_41
  · exact lpChunk215_8_42
  · exact lpChunk215_8_43
  · exact lpChunk215_8_44
  · exact lpChunk215_8_45
  · exact lpChunk215_8_46
  · exact lpChunk215_8_47
  · exact lpChunk215_8_48
  · exact lpChunk215_8_49
  · exact lpChunk215_8_50
  · exact lpChunk215_8_51
  · exact lpChunk215_8_52
  · exact lpChunk215_8_53
  · exact lpChunk215_8_54
  · exact lpChunk215_8_55
  · exact lpChunk215_8_56
  · exact lpChunk215_8_57
  · exact lpChunk215_8_58
  · exact lpChunk215_8_59
  · exact lpChunk215_8_60
  · exact lpChunk215_8_61
  · exact lpChunk215_8_62
  · exact lpChunk215_8_63
def lpNode215_8 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_8 := .leaf lpCombo215_8
  (lpPass_from_sparse_chunks tenOrbitShape215 (shapeKnown 10 tenOrbitShape215) lpAssume215_8 lpCombo215_8 (fun j => lpChunkClaim215_8[j]!)
    (by decide +kernel) lpAll215_8 (by decide +kernel))

#print axioms lpNode215_8

end UnionClosedBoundary.FiniteMask
