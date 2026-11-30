import CardinalityTenOrbitCert6Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim6_5 : List ℤ := [-2, 0, 0, 0, 0, 0, 0, 0, -40, -38, -37, -17, -76, -48, -47, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, -8, -8, -3, 0, 0, 0, 0, -28, -7, -7, 0, -11, 0, 0, 0, -32, -13, -15, -2, 0, 0, 0, 0, -18, 0, -6, 0, -41, -8, 0, 0]
private theorem lpChunk6_5_0 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk6_5_1 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_2 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_3 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_4 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_5 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_6 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_7 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_8 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 8 = (-40:ℤ) := by decide +kernel
private theorem lpChunk6_5_9 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 9 = (-38:ℤ) := by decide +kernel
private theorem lpChunk6_5_10 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 10 = (-37:ℤ) := by decide +kernel
private theorem lpChunk6_5_11 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 11 = (-17:ℤ) := by decide +kernel
private theorem lpChunk6_5_12 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 12 = (-76:ℤ) := by decide +kernel
private theorem lpChunk6_5_13 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 13 = (-48:ℤ) := by decide +kernel
private theorem lpChunk6_5_14 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 14 = (-47:ℤ) := by decide +kernel
private theorem lpChunk6_5_15 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 15 = (-18:ℤ) := by decide +kernel
private theorem lpChunk6_5_16 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_17 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_18 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_19 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_20 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_21 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_22 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_23 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_24 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_25 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_26 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_27 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_28 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_29 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_30 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_31 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_32 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 32 = (-12:ℤ) := by decide +kernel
private theorem lpChunk6_5_33 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 33 = (-8:ℤ) := by decide +kernel
private theorem lpChunk6_5_34 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk6_5_35 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_5_36 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_37 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_38 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_39 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_40 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 40 = (-28:ℤ) := by decide +kernel
private theorem lpChunk6_5_41 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 41 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_5_42 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 42 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_5_43 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_44 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 44 = (-11:ℤ) := by decide +kernel
private theorem lpChunk6_5_45 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_46 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_47 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_48 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 48 = (-32:ℤ) := by decide +kernel
private theorem lpChunk6_5_49 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 49 = (-13:ℤ) := by decide +kernel
private theorem lpChunk6_5_50 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 50 = (-15:ℤ) := by decide +kernel
private theorem lpChunk6_5_51 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk6_5_52 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_53 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_54 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_55 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_56 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 56 = (-18:ℤ) := by decide +kernel
private theorem lpChunk6_5_57 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_58 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 58 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_5_59 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_60 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 60 = (-41:ℤ) := by decide +kernel
private theorem lpChunk6_5_61 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 61 = (-8:ℤ) := by decide +kernel
private theorem lpChunk6_5_62 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_5_63 : lpSparseChunkValue tenOrbitShape6 lpCombo6_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll6_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape6 lpCombo6_5 j.val = lpChunkClaim6_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk6_5_0
  · exact lpChunk6_5_1
  · exact lpChunk6_5_2
  · exact lpChunk6_5_3
  · exact lpChunk6_5_4
  · exact lpChunk6_5_5
  · exact lpChunk6_5_6
  · exact lpChunk6_5_7
  · exact lpChunk6_5_8
  · exact lpChunk6_5_9
  · exact lpChunk6_5_10
  · exact lpChunk6_5_11
  · exact lpChunk6_5_12
  · exact lpChunk6_5_13
  · exact lpChunk6_5_14
  · exact lpChunk6_5_15
  · exact lpChunk6_5_16
  · exact lpChunk6_5_17
  · exact lpChunk6_5_18
  · exact lpChunk6_5_19
  · exact lpChunk6_5_20
  · exact lpChunk6_5_21
  · exact lpChunk6_5_22
  · exact lpChunk6_5_23
  · exact lpChunk6_5_24
  · exact lpChunk6_5_25
  · exact lpChunk6_5_26
  · exact lpChunk6_5_27
  · exact lpChunk6_5_28
  · exact lpChunk6_5_29
  · exact lpChunk6_5_30
  · exact lpChunk6_5_31
  · exact lpChunk6_5_32
  · exact lpChunk6_5_33
  · exact lpChunk6_5_34
  · exact lpChunk6_5_35
  · exact lpChunk6_5_36
  · exact lpChunk6_5_37
  · exact lpChunk6_5_38
  · exact lpChunk6_5_39
  · exact lpChunk6_5_40
  · exact lpChunk6_5_41
  · exact lpChunk6_5_42
  · exact lpChunk6_5_43
  · exact lpChunk6_5_44
  · exact lpChunk6_5_45
  · exact lpChunk6_5_46
  · exact lpChunk6_5_47
  · exact lpChunk6_5_48
  · exact lpChunk6_5_49
  · exact lpChunk6_5_50
  · exact lpChunk6_5_51
  · exact lpChunk6_5_52
  · exact lpChunk6_5_53
  · exact lpChunk6_5_54
  · exact lpChunk6_5_55
  · exact lpChunk6_5_56
  · exact lpChunk6_5_57
  · exact lpChunk6_5_58
  · exact lpChunk6_5_59
  · exact lpChunk6_5_60
  · exact lpChunk6_5_61
  · exact lpChunk6_5_62
  · exact lpChunk6_5_63
def lpNode6_5 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_5 := .leaf lpCombo6_5
  (lpPass_from_sparse_chunks tenOrbitShape6 (shapeKnown 10 tenOrbitShape6) lpAssume6_5 lpCombo6_5 (fun j => lpChunkClaim6_5[j]!)
    (by decide +kernel) lpAll6_5 (by decide +kernel))

#print axioms lpNode6_5

end UnionClosedBoundary.FiniteMask
