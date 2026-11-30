import CardinalityTenOrbitCert66Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim66_4 : List ℤ := [-3, -2, -1, -1, -8, -6, -5, 0, -7, -5, -6, -1, -17, -6, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32, -20, -21, -5, -40, -16, -15, -2, -41, -16, -16, -2, -41, -11, -12, -1]
private theorem lpChunk66_4_0 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk66_4_1 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_4_2 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_4_3 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 3 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_4_4 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk66_4_5 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk66_4_6 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 6 = (-5:ℤ) := by decide +kernel
private theorem lpChunk66_4_7 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_8 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk66_4_9 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 9 = (-5:ℤ) := by decide +kernel
private theorem lpChunk66_4_10 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk66_4_11 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 11 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_4_12 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 12 = (-17:ℤ) := by decide +kernel
private theorem lpChunk66_4_13 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 13 = (-6:ℤ) := by decide +kernel
private theorem lpChunk66_4_14 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 14 = (-7:ℤ) := by decide +kernel
private theorem lpChunk66_4_15 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_16 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_17 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_18 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_19 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_20 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_21 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_22 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_23 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_24 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_25 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_26 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_27 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_28 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_29 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_30 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_31 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_32 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_33 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_34 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_35 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_36 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_37 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_38 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_39 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_40 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_41 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_42 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_43 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_44 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_45 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_46 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_47 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_4_48 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 48 = (-32:ℤ) := by decide +kernel
private theorem lpChunk66_4_49 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 49 = (-20:ℤ) := by decide +kernel
private theorem lpChunk66_4_50 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 50 = (-21:ℤ) := by decide +kernel
private theorem lpChunk66_4_51 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk66_4_52 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 52 = (-40:ℤ) := by decide +kernel
private theorem lpChunk66_4_53 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 53 = (-16:ℤ) := by decide +kernel
private theorem lpChunk66_4_54 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 54 = (-15:ℤ) := by decide +kernel
private theorem lpChunk66_4_55 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_4_56 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 56 = (-41:ℤ) := by decide +kernel
private theorem lpChunk66_4_57 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 57 = (-16:ℤ) := by decide +kernel
private theorem lpChunk66_4_58 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 58 = (-16:ℤ) := by decide +kernel
private theorem lpChunk66_4_59 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_4_60 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 60 = (-41:ℤ) := by decide +kernel
private theorem lpChunk66_4_61 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 61 = (-11:ℤ) := by decide +kernel
private theorem lpChunk66_4_62 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk66_4_63 : lpSparseChunkValue tenOrbitShape66 lpCombo66_4 63 = (-1:ℤ) := by decide +kernel
private theorem lpAll66_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape66 lpCombo66_4 j.val = lpChunkClaim66_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk66_4_0
  · exact lpChunk66_4_1
  · exact lpChunk66_4_2
  · exact lpChunk66_4_3
  · exact lpChunk66_4_4
  · exact lpChunk66_4_5
  · exact lpChunk66_4_6
  · exact lpChunk66_4_7
  · exact lpChunk66_4_8
  · exact lpChunk66_4_9
  · exact lpChunk66_4_10
  · exact lpChunk66_4_11
  · exact lpChunk66_4_12
  · exact lpChunk66_4_13
  · exact lpChunk66_4_14
  · exact lpChunk66_4_15
  · exact lpChunk66_4_16
  · exact lpChunk66_4_17
  · exact lpChunk66_4_18
  · exact lpChunk66_4_19
  · exact lpChunk66_4_20
  · exact lpChunk66_4_21
  · exact lpChunk66_4_22
  · exact lpChunk66_4_23
  · exact lpChunk66_4_24
  · exact lpChunk66_4_25
  · exact lpChunk66_4_26
  · exact lpChunk66_4_27
  · exact lpChunk66_4_28
  · exact lpChunk66_4_29
  · exact lpChunk66_4_30
  · exact lpChunk66_4_31
  · exact lpChunk66_4_32
  · exact lpChunk66_4_33
  · exact lpChunk66_4_34
  · exact lpChunk66_4_35
  · exact lpChunk66_4_36
  · exact lpChunk66_4_37
  · exact lpChunk66_4_38
  · exact lpChunk66_4_39
  · exact lpChunk66_4_40
  · exact lpChunk66_4_41
  · exact lpChunk66_4_42
  · exact lpChunk66_4_43
  · exact lpChunk66_4_44
  · exact lpChunk66_4_45
  · exact lpChunk66_4_46
  · exact lpChunk66_4_47
  · exact lpChunk66_4_48
  · exact lpChunk66_4_49
  · exact lpChunk66_4_50
  · exact lpChunk66_4_51
  · exact lpChunk66_4_52
  · exact lpChunk66_4_53
  · exact lpChunk66_4_54
  · exact lpChunk66_4_55
  · exact lpChunk66_4_56
  · exact lpChunk66_4_57
  · exact lpChunk66_4_58
  · exact lpChunk66_4_59
  · exact lpChunk66_4_60
  · exact lpChunk66_4_61
  · exact lpChunk66_4_62
  · exact lpChunk66_4_63
def lpNode66_4 : ShapeUnsat 10 tenOrbitShape66 lpAssume66_4 := .leaf lpCombo66_4
  (lpPass_from_sparse_chunks tenOrbitShape66 (shapeKnown 10 tenOrbitShape66) lpAssume66_4 lpCombo66_4 (fun j => lpChunkClaim66_4[j]!)
    (by decide +kernel) lpAll66_4 (by decide +kernel))

#print axioms lpNode66_4

end UnionClosedBoundary.FiniteMask
