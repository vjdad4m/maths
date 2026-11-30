import CardinalityTenOrbitCert215Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim215_6 : List ℤ := [-1, -10, 0, 0, 0, -6, 0, 0, -3, -17, 0, 0, 0, -9, 0, 0, -3, -16, 0, 0, 0, -6, 0, 0, -3, -23, 0, 0, 0, -3, 0, 0, -3, -22, 0, 0, 0, -6, 0, 0, -3, -23, 0, 0, 0, -3, 0, 0, -4, -23, 0, 0, 0, -3, 0, 0, -6, -14, 0, 0, 0, -6, 0, -12]
private theorem lpChunk215_6_0 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_6_1 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 1 = (-10:ℤ) := by decide +kernel
private theorem lpChunk215_6_2 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_3 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_4 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_5 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_6_6 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_7 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_8 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_9 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 9 = (-17:ℤ) := by decide +kernel
private theorem lpChunk215_6_10 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_11 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_12 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_13 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 13 = (-9:ℤ) := by decide +kernel
private theorem lpChunk215_6_14 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_15 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_16 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 16 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_17 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 17 = (-16:ℤ) := by decide +kernel
private theorem lpChunk215_6_18 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_19 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_20 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_21 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_6_22 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_23 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_24 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_25 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 25 = (-23:ℤ) := by decide +kernel
private theorem lpChunk215_6_26 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_27 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_28 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_29 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_30 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_31 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_32 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_33 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 33 = (-22:ℤ) := by decide +kernel
private theorem lpChunk215_6_34 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_35 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_36 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_37 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 37 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_6_38 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_39 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_40 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_41 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 41 = (-23:ℤ) := by decide +kernel
private theorem lpChunk215_6_42 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_43 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_44 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_45 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_46 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_47 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_48 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_6_49 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 49 = (-23:ℤ) := by decide +kernel
private theorem lpChunk215_6_50 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_51 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_52 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_53 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_6_54 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_55 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_56 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 56 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_6_57 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 57 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_6_58 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_59 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_60 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_61 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 61 = (-6:ℤ) := by decide +kernel
private theorem lpChunk215_6_62 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_6_63 : lpSparseChunkValue tenOrbitShape215 lpCombo215_6 63 = (-12:ℤ) := by decide +kernel
private theorem lpAll215_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape215 lpCombo215_6 j.val = lpChunkClaim215_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk215_6_0
  · exact lpChunk215_6_1
  · exact lpChunk215_6_2
  · exact lpChunk215_6_3
  · exact lpChunk215_6_4
  · exact lpChunk215_6_5
  · exact lpChunk215_6_6
  · exact lpChunk215_6_7
  · exact lpChunk215_6_8
  · exact lpChunk215_6_9
  · exact lpChunk215_6_10
  · exact lpChunk215_6_11
  · exact lpChunk215_6_12
  · exact lpChunk215_6_13
  · exact lpChunk215_6_14
  · exact lpChunk215_6_15
  · exact lpChunk215_6_16
  · exact lpChunk215_6_17
  · exact lpChunk215_6_18
  · exact lpChunk215_6_19
  · exact lpChunk215_6_20
  · exact lpChunk215_6_21
  · exact lpChunk215_6_22
  · exact lpChunk215_6_23
  · exact lpChunk215_6_24
  · exact lpChunk215_6_25
  · exact lpChunk215_6_26
  · exact lpChunk215_6_27
  · exact lpChunk215_6_28
  · exact lpChunk215_6_29
  · exact lpChunk215_6_30
  · exact lpChunk215_6_31
  · exact lpChunk215_6_32
  · exact lpChunk215_6_33
  · exact lpChunk215_6_34
  · exact lpChunk215_6_35
  · exact lpChunk215_6_36
  · exact lpChunk215_6_37
  · exact lpChunk215_6_38
  · exact lpChunk215_6_39
  · exact lpChunk215_6_40
  · exact lpChunk215_6_41
  · exact lpChunk215_6_42
  · exact lpChunk215_6_43
  · exact lpChunk215_6_44
  · exact lpChunk215_6_45
  · exact lpChunk215_6_46
  · exact lpChunk215_6_47
  · exact lpChunk215_6_48
  · exact lpChunk215_6_49
  · exact lpChunk215_6_50
  · exact lpChunk215_6_51
  · exact lpChunk215_6_52
  · exact lpChunk215_6_53
  · exact lpChunk215_6_54
  · exact lpChunk215_6_55
  · exact lpChunk215_6_56
  · exact lpChunk215_6_57
  · exact lpChunk215_6_58
  · exact lpChunk215_6_59
  · exact lpChunk215_6_60
  · exact lpChunk215_6_61
  · exact lpChunk215_6_62
  · exact lpChunk215_6_63
def lpNode215_6 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_6 := .leaf lpCombo215_6
  (lpPass_from_sparse_chunks tenOrbitShape215 (shapeKnown 10 tenOrbitShape215) lpAssume215_6 lpCombo215_6 (fun j => lpChunkClaim215_6[j]!)
    (by decide +kernel) lpAll215_6 (by decide +kernel))

#print axioms lpNode215_6

end UnionClosedBoundary.FiniteMask
