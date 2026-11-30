import CardinalityTenOrbitCert13Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim13_3 : List ℤ := [-2, -16, 0, 0, -12, -57, -26, -60, 0, 0, 0, 0, 0, 0, 0, 0, -5, -31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -21, 0, 0, 0, 0, 0, -21, -4, -25, 0, 0, 0, -21, -14, -80]
private theorem lpChunk13_3_0 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk13_3_1 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk13_3_2 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_3 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_4 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 4 = (-12:ℤ) := by decide +kernel
private theorem lpChunk13_3_5 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 5 = (-57:ℤ) := by decide +kernel
private theorem lpChunk13_3_6 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 6 = (-26:ℤ) := by decide +kernel
private theorem lpChunk13_3_7 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 7 = (-60:ℤ) := by decide +kernel
private theorem lpChunk13_3_8 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_9 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_10 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_11 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_12 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_13 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_14 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_15 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_16 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 16 = (-5:ℤ) := by decide +kernel
private theorem lpChunk13_3_17 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 17 = (-31:ℤ) := by decide +kernel
private theorem lpChunk13_3_18 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_19 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_20 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_21 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_22 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_23 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_24 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_25 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_26 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_27 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_28 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_29 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_30 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_31 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_32 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk13_3_33 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 33 = (-10:ℤ) := by decide +kernel
private theorem lpChunk13_3_34 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_35 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_36 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_37 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_38 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_39 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_40 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_41 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_42 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_43 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_44 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_45 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_46 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_47 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_48 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk13_3_49 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 49 = (-21:ℤ) := by decide +kernel
private theorem lpChunk13_3_50 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_51 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_52 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_53 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_54 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_55 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 55 = (-21:ℤ) := by decide +kernel
private theorem lpChunk13_3_56 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 56 = (-4:ℤ) := by decide +kernel
private theorem lpChunk13_3_57 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 57 = (-25:ℤ) := by decide +kernel
private theorem lpChunk13_3_58 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_59 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_60 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk13_3_61 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 61 = (-21:ℤ) := by decide +kernel
private theorem lpChunk13_3_62 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk13_3_63 : lpSparseChunkValue tenOrbitShape13 lpCombo13_3 63 = (-80:ℤ) := by decide +kernel
private theorem lpAll13_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape13 lpCombo13_3 j.val = lpChunkClaim13_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk13_3_0
  · exact lpChunk13_3_1
  · exact lpChunk13_3_2
  · exact lpChunk13_3_3
  · exact lpChunk13_3_4
  · exact lpChunk13_3_5
  · exact lpChunk13_3_6
  · exact lpChunk13_3_7
  · exact lpChunk13_3_8
  · exact lpChunk13_3_9
  · exact lpChunk13_3_10
  · exact lpChunk13_3_11
  · exact lpChunk13_3_12
  · exact lpChunk13_3_13
  · exact lpChunk13_3_14
  · exact lpChunk13_3_15
  · exact lpChunk13_3_16
  · exact lpChunk13_3_17
  · exact lpChunk13_3_18
  · exact lpChunk13_3_19
  · exact lpChunk13_3_20
  · exact lpChunk13_3_21
  · exact lpChunk13_3_22
  · exact lpChunk13_3_23
  · exact lpChunk13_3_24
  · exact lpChunk13_3_25
  · exact lpChunk13_3_26
  · exact lpChunk13_3_27
  · exact lpChunk13_3_28
  · exact lpChunk13_3_29
  · exact lpChunk13_3_30
  · exact lpChunk13_3_31
  · exact lpChunk13_3_32
  · exact lpChunk13_3_33
  · exact lpChunk13_3_34
  · exact lpChunk13_3_35
  · exact lpChunk13_3_36
  · exact lpChunk13_3_37
  · exact lpChunk13_3_38
  · exact lpChunk13_3_39
  · exact lpChunk13_3_40
  · exact lpChunk13_3_41
  · exact lpChunk13_3_42
  · exact lpChunk13_3_43
  · exact lpChunk13_3_44
  · exact lpChunk13_3_45
  · exact lpChunk13_3_46
  · exact lpChunk13_3_47
  · exact lpChunk13_3_48
  · exact lpChunk13_3_49
  · exact lpChunk13_3_50
  · exact lpChunk13_3_51
  · exact lpChunk13_3_52
  · exact lpChunk13_3_53
  · exact lpChunk13_3_54
  · exact lpChunk13_3_55
  · exact lpChunk13_3_56
  · exact lpChunk13_3_57
  · exact lpChunk13_3_58
  · exact lpChunk13_3_59
  · exact lpChunk13_3_60
  · exact lpChunk13_3_61
  · exact lpChunk13_3_62
  · exact lpChunk13_3_63
def lpNode13_3 : ShapeUnsat 10 tenOrbitShape13 lpAssume13_3 := .leaf lpCombo13_3
  (lpPass_from_sparse_chunks tenOrbitShape13 (shapeKnown 10 tenOrbitShape13) lpAssume13_3 lpCombo13_3 (fun j => lpChunkClaim13_3[j]!)
    (by decide +kernel) lpAll13_3 (by decide +kernel))

#print axioms lpNode13_3

end UnionClosedBoundary.FiniteMask
