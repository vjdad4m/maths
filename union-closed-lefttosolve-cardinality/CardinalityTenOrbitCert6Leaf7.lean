import CardinalityTenOrbitCert6Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim6_7 : List ℤ := [-12, -24, -25, -40, 0, 0, 0, 0, -36, -19, -19, -39, -24, -13, -12, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, -4, 0, 0, 0, 0, -12, 0, -5, -9, -6, 0, 0, 0, 0, -11, -13, -13, -19, 0, -10, -10, -35]
private theorem lpChunk6_7_0 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 0 = (-12:ℤ) := by decide +kernel
private theorem lpChunk6_7_1 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 1 = (-24:ℤ) := by decide +kernel
private theorem lpChunk6_7_2 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 2 = (-25:ℤ) := by decide +kernel
private theorem lpChunk6_7_3 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 3 = (-40:ℤ) := by decide +kernel
private theorem lpChunk6_7_4 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_5 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_6 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_7 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_8 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 8 = (-36:ℤ) := by decide +kernel
private theorem lpChunk6_7_9 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 9 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_7_10 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 10 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_7_11 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 11 = (-39:ℤ) := by decide +kernel
private theorem lpChunk6_7_12 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 12 = (-24:ℤ) := by decide +kernel
private theorem lpChunk6_7_13 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 13 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_7_14 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 14 = (-12:ℤ) := by decide +kernel
private theorem lpChunk6_7_15 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 15 = (-14:ℤ) := by decide +kernel
private theorem lpChunk6_7_16 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_17 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_18 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_19 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_20 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_21 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_22 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_23 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_24 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_25 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_26 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_27 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_28 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_29 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_30 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_31 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_32 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_33 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_34 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_35 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_36 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_37 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_38 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_39 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_40 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk6_7_41 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk6_7_42 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk6_7_43 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_44 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_45 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_46 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_47 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 47 = (-12:ℤ) := by decide +kernel
private theorem lpChunk6_7_48 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_49 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 49 = (-5:ℤ) := by decide +kernel
private theorem lpChunk6_7_50 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 50 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_7_51 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 51 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_7_52 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_53 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_54 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_55 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_56 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 56 = (-11:ℤ) := by decide +kernel
private theorem lpChunk6_7_57 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 57 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_7_58 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 58 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_7_59 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 59 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_7_60 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_7_61 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 61 = (-10:ℤ) := by decide +kernel
private theorem lpChunk6_7_62 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 62 = (-10:ℤ) := by decide +kernel
private theorem lpChunk6_7_63 : lpSparseChunkValue tenOrbitShape6 lpCombo6_7 63 = (-35:ℤ) := by decide +kernel
private theorem lpAll6_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape6 lpCombo6_7 j.val = lpChunkClaim6_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk6_7_0
  · exact lpChunk6_7_1
  · exact lpChunk6_7_2
  · exact lpChunk6_7_3
  · exact lpChunk6_7_4
  · exact lpChunk6_7_5
  · exact lpChunk6_7_6
  · exact lpChunk6_7_7
  · exact lpChunk6_7_8
  · exact lpChunk6_7_9
  · exact lpChunk6_7_10
  · exact lpChunk6_7_11
  · exact lpChunk6_7_12
  · exact lpChunk6_7_13
  · exact lpChunk6_7_14
  · exact lpChunk6_7_15
  · exact lpChunk6_7_16
  · exact lpChunk6_7_17
  · exact lpChunk6_7_18
  · exact lpChunk6_7_19
  · exact lpChunk6_7_20
  · exact lpChunk6_7_21
  · exact lpChunk6_7_22
  · exact lpChunk6_7_23
  · exact lpChunk6_7_24
  · exact lpChunk6_7_25
  · exact lpChunk6_7_26
  · exact lpChunk6_7_27
  · exact lpChunk6_7_28
  · exact lpChunk6_7_29
  · exact lpChunk6_7_30
  · exact lpChunk6_7_31
  · exact lpChunk6_7_32
  · exact lpChunk6_7_33
  · exact lpChunk6_7_34
  · exact lpChunk6_7_35
  · exact lpChunk6_7_36
  · exact lpChunk6_7_37
  · exact lpChunk6_7_38
  · exact lpChunk6_7_39
  · exact lpChunk6_7_40
  · exact lpChunk6_7_41
  · exact lpChunk6_7_42
  · exact lpChunk6_7_43
  · exact lpChunk6_7_44
  · exact lpChunk6_7_45
  · exact lpChunk6_7_46
  · exact lpChunk6_7_47
  · exact lpChunk6_7_48
  · exact lpChunk6_7_49
  · exact lpChunk6_7_50
  · exact lpChunk6_7_51
  · exact lpChunk6_7_52
  · exact lpChunk6_7_53
  · exact lpChunk6_7_54
  · exact lpChunk6_7_55
  · exact lpChunk6_7_56
  · exact lpChunk6_7_57
  · exact lpChunk6_7_58
  · exact lpChunk6_7_59
  · exact lpChunk6_7_60
  · exact lpChunk6_7_61
  · exact lpChunk6_7_62
  · exact lpChunk6_7_63
def lpNode6_7 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_7 := .leaf lpCombo6_7
  (lpPass_from_sparse_chunks tenOrbitShape6 (shapeKnown 10 tenOrbitShape6) lpAssume6_7 lpCombo6_7 (fun j => lpChunkClaim6_7[j]!)
    (by decide +kernel) lpAll6_7 (by decide +kernel))

#print axioms lpNode6_7

end UnionClosedBoundary.FiniteMask
