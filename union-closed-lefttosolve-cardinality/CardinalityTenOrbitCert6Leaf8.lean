import CardinalityTenOrbitCert6Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim6_8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -3, -1, 0, 0, -3, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19, -7, -10, -6, 0, 0, 0, 0, -9, -9, -9, 0, -22, -11, -9, -7, -21, -9, -8, -3, 0, 0, 0, 0, -2, -1, -1, -7, -3, -11, -11, -30]
private theorem lpChunk6_8_0 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_1 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_2 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_3 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_4 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_5 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_6 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_7 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_8 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_8_9 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk6_8_10 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_11 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_12 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_8_13 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_14 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 14 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_8_15 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_16 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_17 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_18 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_19 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_20 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_21 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_22 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_23 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_24 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_25 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_26 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_27 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_28 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_29 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_30 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_31 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_32 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 32 = (-19:ℤ) := by decide +kernel
private theorem lpChunk6_8_33 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 33 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_8_34 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 34 = (-10:ℤ) := by decide +kernel
private theorem lpChunk6_8_35 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk6_8_36 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_37 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_38 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_39 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_40 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_8_41 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 41 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_8_42 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 42 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_8_43 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_44 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 44 = (-22:ℤ) := by decide +kernel
private theorem lpChunk6_8_45 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 45 = (-11:ℤ) := by decide +kernel
private theorem lpChunk6_8_46 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 46 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_8_47 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 47 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_8_48 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 48 = (-21:ℤ) := by decide +kernel
private theorem lpChunk6_8_49 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 49 = (-9:ℤ) := by decide +kernel
private theorem lpChunk6_8_50 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk6_8_51 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_8_52 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_53 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_54 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_55 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk6_8_56 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk6_8_57 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk6_8_58 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk6_8_59 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 59 = (-7:ℤ) := by decide +kernel
private theorem lpChunk6_8_60 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk6_8_61 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 61 = (-11:ℤ) := by decide +kernel
private theorem lpChunk6_8_62 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk6_8_63 : lpSparseChunkValue tenOrbitShape6 lpCombo6_8 63 = (-30:ℤ) := by decide +kernel
private theorem lpAll6_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape6 lpCombo6_8 j.val = lpChunkClaim6_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk6_8_0
  · exact lpChunk6_8_1
  · exact lpChunk6_8_2
  · exact lpChunk6_8_3
  · exact lpChunk6_8_4
  · exact lpChunk6_8_5
  · exact lpChunk6_8_6
  · exact lpChunk6_8_7
  · exact lpChunk6_8_8
  · exact lpChunk6_8_9
  · exact lpChunk6_8_10
  · exact lpChunk6_8_11
  · exact lpChunk6_8_12
  · exact lpChunk6_8_13
  · exact lpChunk6_8_14
  · exact lpChunk6_8_15
  · exact lpChunk6_8_16
  · exact lpChunk6_8_17
  · exact lpChunk6_8_18
  · exact lpChunk6_8_19
  · exact lpChunk6_8_20
  · exact lpChunk6_8_21
  · exact lpChunk6_8_22
  · exact lpChunk6_8_23
  · exact lpChunk6_8_24
  · exact lpChunk6_8_25
  · exact lpChunk6_8_26
  · exact lpChunk6_8_27
  · exact lpChunk6_8_28
  · exact lpChunk6_8_29
  · exact lpChunk6_8_30
  · exact lpChunk6_8_31
  · exact lpChunk6_8_32
  · exact lpChunk6_8_33
  · exact lpChunk6_8_34
  · exact lpChunk6_8_35
  · exact lpChunk6_8_36
  · exact lpChunk6_8_37
  · exact lpChunk6_8_38
  · exact lpChunk6_8_39
  · exact lpChunk6_8_40
  · exact lpChunk6_8_41
  · exact lpChunk6_8_42
  · exact lpChunk6_8_43
  · exact lpChunk6_8_44
  · exact lpChunk6_8_45
  · exact lpChunk6_8_46
  · exact lpChunk6_8_47
  · exact lpChunk6_8_48
  · exact lpChunk6_8_49
  · exact lpChunk6_8_50
  · exact lpChunk6_8_51
  · exact lpChunk6_8_52
  · exact lpChunk6_8_53
  · exact lpChunk6_8_54
  · exact lpChunk6_8_55
  · exact lpChunk6_8_56
  · exact lpChunk6_8_57
  · exact lpChunk6_8_58
  · exact lpChunk6_8_59
  · exact lpChunk6_8_60
  · exact lpChunk6_8_61
  · exact lpChunk6_8_62
  · exact lpChunk6_8_63
def lpNode6_8 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_8 := .leaf lpCombo6_8
  (lpPass_from_sparse_chunks tenOrbitShape6 (shapeKnown 10 tenOrbitShape6) lpAssume6_8 lpCombo6_8 (fun j => lpChunkClaim6_8[j]!)
    (by decide +kernel) lpAll6_8 (by decide +kernel))

#print axioms lpNode6_8

end UnionClosedBoundary.FiniteMask
