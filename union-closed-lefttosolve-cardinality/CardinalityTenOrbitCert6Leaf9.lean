import CardinalityTenOrbitCert6Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim6_9 : List ℤ := [0, 0, 0, -9, 0, 0, 0, 0, 0, -5, -5, -21, 0, -6, -5, -55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, -6, -29, 0, 0, 0, 0, -2, -6, -5, -14, -2, -8, -7, -33, 0, -5, -7, -40, 0, 0, 0, 0, -2, -15, -14, -41, -3, -22, -19, -120]
private theorem lpChunk6_9_0 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_1 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_2 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_3 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 3 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_9_4 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_5 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_6 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_7 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_8 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_9 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 9 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_9_10 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 10 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_9_11 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 11 = (-21:ℤ) := by decide +kernel
private theorem lpChunk6_9_12 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_13 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 13 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_9_14 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_9_15 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 15 = (-55:ℤ) := by decide +kernel
private theorem lpChunk6_9_16 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_17 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_18 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_19 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_20 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_21 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_22 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_23 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_24 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_25 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_26 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_27 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_28 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_29 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_30 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_31 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_32 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_33 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 33 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_9_34 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_9_35 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 35 = (-29:ℤ) := by decide +kernel
private theorem lpChunk6_9_36 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_37 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_38 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_39 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_40 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk6_9_41 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 41 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_9_42 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_9_43 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 43 = (-14:ℤ) := by decide +kernel
private theorem lpChunk6_9_44 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk6_9_45 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 45 = (-8:ℤ) := by decide +kernel
private theorem lpChunk6_9_46 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 46 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_9_47 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 47 = (-33:ℤ) := by decide +kernel
private theorem lpChunk6_9_48 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_49 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 49 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_9_50 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 50 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_9_51 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 51 = (-40:ℤ) := by decide +kernel
private theorem lpChunk6_9_52 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_53 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_54 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_55 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_9_56 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk6_9_57 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 57 = (-15:ℤ) := by decide +kernel
private theorem lpChunk6_9_58 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk6_9_59 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 59 = (-41:ℤ) := by decide +kernel
private theorem lpChunk6_9_60 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_9_61 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 61 = (-22:ℤ) := by decide +kernel
private theorem lpChunk6_9_62 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 62 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_9_63 : lpSparseChunkValue tenOrbitShape6 lpCombo6_9 63 = (-120:ℤ) := by decide +kernel
private theorem lpAll6_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape6 lpCombo6_9 j.val = lpChunkClaim6_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk6_9_0
  · exact lpChunk6_9_1
  · exact lpChunk6_9_2
  · exact lpChunk6_9_3
  · exact lpChunk6_9_4
  · exact lpChunk6_9_5
  · exact lpChunk6_9_6
  · exact lpChunk6_9_7
  · exact lpChunk6_9_8
  · exact lpChunk6_9_9
  · exact lpChunk6_9_10
  · exact lpChunk6_9_11
  · exact lpChunk6_9_12
  · exact lpChunk6_9_13
  · exact lpChunk6_9_14
  · exact lpChunk6_9_15
  · exact lpChunk6_9_16
  · exact lpChunk6_9_17
  · exact lpChunk6_9_18
  · exact lpChunk6_9_19
  · exact lpChunk6_9_20
  · exact lpChunk6_9_21
  · exact lpChunk6_9_22
  · exact lpChunk6_9_23
  · exact lpChunk6_9_24
  · exact lpChunk6_9_25
  · exact lpChunk6_9_26
  · exact lpChunk6_9_27
  · exact lpChunk6_9_28
  · exact lpChunk6_9_29
  · exact lpChunk6_9_30
  · exact lpChunk6_9_31
  · exact lpChunk6_9_32
  · exact lpChunk6_9_33
  · exact lpChunk6_9_34
  · exact lpChunk6_9_35
  · exact lpChunk6_9_36
  · exact lpChunk6_9_37
  · exact lpChunk6_9_38
  · exact lpChunk6_9_39
  · exact lpChunk6_9_40
  · exact lpChunk6_9_41
  · exact lpChunk6_9_42
  · exact lpChunk6_9_43
  · exact lpChunk6_9_44
  · exact lpChunk6_9_45
  · exact lpChunk6_9_46
  · exact lpChunk6_9_47
  · exact lpChunk6_9_48
  · exact lpChunk6_9_49
  · exact lpChunk6_9_50
  · exact lpChunk6_9_51
  · exact lpChunk6_9_52
  · exact lpChunk6_9_53
  · exact lpChunk6_9_54
  · exact lpChunk6_9_55
  · exact lpChunk6_9_56
  · exact lpChunk6_9_57
  · exact lpChunk6_9_58
  · exact lpChunk6_9_59
  · exact lpChunk6_9_60
  · exact lpChunk6_9_61
  · exact lpChunk6_9_62
  · exact lpChunk6_9_63
def lpNode6_9 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_9 := .leaf lpCombo6_9
  (lpPass_from_sparse_chunks tenOrbitShape6 (shapeKnown 10 tenOrbitShape6) lpAssume6_9 lpCombo6_9 (fun j => lpChunkClaim6_9[j]!)
    (by decide +kernel) lpAll6_9 (by decide +kernel))

#print axioms lpNode6_9

end UnionClosedBoundary.FiniteMask
