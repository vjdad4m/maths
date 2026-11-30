import CardinalityTenOrbitCert215Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim215_7 : List ℤ := [-4, -16, 0, 0, -1, -3, 0, 0, -1, -2, 0, 0, -2, 0, 0, 0, -14, -30, 0, 0, -3, -5, 0, 0, -3, -3, 0, 0, 0, 0, 0, 0, -14, -30, 0, 0, -3, -3, 0, 0, -3, -4, 0, 0, 0, 0, 0, 0, -25, -40, 0, 0, -5, -4, 0, 0, -3, -3, 0, 0, 0, 0, 0, 0]
private theorem lpChunk215_7_0 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_7_1 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk215_7_2 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_3 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_4 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_7_5 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 5 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_6 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_7 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_8 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk215_7_9 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_7_10 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_11 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_12 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk215_7_13 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_14 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_15 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_16 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 16 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_7_17 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 17 = (-30:ℤ) := by decide +kernel
private theorem lpChunk215_7_18 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_19 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_20 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_21 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk215_7_22 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_23 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_24 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_25 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_26 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_27 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_28 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_29 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_30 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_31 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_32 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 32 = (-14:ℤ) := by decide +kernel
private theorem lpChunk215_7_33 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 33 = (-30:ℤ) := by decide +kernel
private theorem lpChunk215_7_34 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_35 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_36 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 36 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_37 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_38 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_39 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_40 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_41 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_7_42 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_43 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_44 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_45 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_46 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_47 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_48 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 48 = (-25:ℤ) := by decide +kernel
private theorem lpChunk215_7_49 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 49 = (-40:ℤ) := by decide +kernel
private theorem lpChunk215_7_50 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_51 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_52 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk215_7_53 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk215_7_54 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_55 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_56 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_57 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 57 = (-3:ℤ) := by decide +kernel
private theorem lpChunk215_7_58 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_59 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_60 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_61 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_62 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk215_7_63 : lpSparseChunkValue tenOrbitShape215 lpCombo215_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll215_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape215 lpCombo215_7 j.val = lpChunkClaim215_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk215_7_0
  · exact lpChunk215_7_1
  · exact lpChunk215_7_2
  · exact lpChunk215_7_3
  · exact lpChunk215_7_4
  · exact lpChunk215_7_5
  · exact lpChunk215_7_6
  · exact lpChunk215_7_7
  · exact lpChunk215_7_8
  · exact lpChunk215_7_9
  · exact lpChunk215_7_10
  · exact lpChunk215_7_11
  · exact lpChunk215_7_12
  · exact lpChunk215_7_13
  · exact lpChunk215_7_14
  · exact lpChunk215_7_15
  · exact lpChunk215_7_16
  · exact lpChunk215_7_17
  · exact lpChunk215_7_18
  · exact lpChunk215_7_19
  · exact lpChunk215_7_20
  · exact lpChunk215_7_21
  · exact lpChunk215_7_22
  · exact lpChunk215_7_23
  · exact lpChunk215_7_24
  · exact lpChunk215_7_25
  · exact lpChunk215_7_26
  · exact lpChunk215_7_27
  · exact lpChunk215_7_28
  · exact lpChunk215_7_29
  · exact lpChunk215_7_30
  · exact lpChunk215_7_31
  · exact lpChunk215_7_32
  · exact lpChunk215_7_33
  · exact lpChunk215_7_34
  · exact lpChunk215_7_35
  · exact lpChunk215_7_36
  · exact lpChunk215_7_37
  · exact lpChunk215_7_38
  · exact lpChunk215_7_39
  · exact lpChunk215_7_40
  · exact lpChunk215_7_41
  · exact lpChunk215_7_42
  · exact lpChunk215_7_43
  · exact lpChunk215_7_44
  · exact lpChunk215_7_45
  · exact lpChunk215_7_46
  · exact lpChunk215_7_47
  · exact lpChunk215_7_48
  · exact lpChunk215_7_49
  · exact lpChunk215_7_50
  · exact lpChunk215_7_51
  · exact lpChunk215_7_52
  · exact lpChunk215_7_53
  · exact lpChunk215_7_54
  · exact lpChunk215_7_55
  · exact lpChunk215_7_56
  · exact lpChunk215_7_57
  · exact lpChunk215_7_58
  · exact lpChunk215_7_59
  · exact lpChunk215_7_60
  · exact lpChunk215_7_61
  · exact lpChunk215_7_62
  · exact lpChunk215_7_63
def lpNode215_7 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_7 := .leaf lpCombo215_7
  (lpPass_from_sparse_chunks tenOrbitShape215 (shapeKnown 10 tenOrbitShape215) lpAssume215_7 lpCombo215_7 (fun j => lpChunkClaim215_7[j]!)
    (by decide +kernel) lpAll215_7 (by decide +kernel))

#print axioms lpNode215_7

end UnionClosedBoundary.FiniteMask
