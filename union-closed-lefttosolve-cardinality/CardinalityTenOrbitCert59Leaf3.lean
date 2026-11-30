import CardinalityTenOrbitCert59Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim59_3 : List ℤ := [0, 0, 0, -17, 0, 0, 0, 0, 0, -3, -6, -36, 0, 0, 0, 0, 0, -3, -6, -34, 0, 0, 0, 0, -5, -12, -15, 0, 0, 0, 0, 0, 0, -3, -6, -36, 0, 0, 0, 0, -2, -11, -15, 0, 0, 0, 0, 0, -3, -11, -15, 0, 0, 0, 0, 0, -11, 0, 0, 0, -16, 0, 0, -12]
private theorem lpChunk59_3_0 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_1 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_2 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_3 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk59_3_4 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_5 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_6 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_7 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_8 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_9 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_3_10 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk59_3_11 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 11 = (-36:ℤ) := by decide +kernel
private theorem lpChunk59_3_12 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_13 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_14 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_15 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_16 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_17 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_3_18 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 18 = (-6:ℤ) := by decide +kernel
private theorem lpChunk59_3_19 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 19 = (-34:ℤ) := by decide +kernel
private theorem lpChunk59_3_20 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_21 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_22 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_23 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_24 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 24 = (-5:ℤ) := by decide +kernel
private theorem lpChunk59_3_25 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 25 = (-12:ℤ) := by decide +kernel
private theorem lpChunk59_3_26 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 26 = (-15:ℤ) := by decide +kernel
private theorem lpChunk59_3_27 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_28 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_29 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_30 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_31 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_32 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_33 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_3_34 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk59_3_35 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 35 = (-36:ℤ) := by decide +kernel
private theorem lpChunk59_3_36 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_37 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_38 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_39 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_40 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_3_41 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 41 = (-11:ℤ) := by decide +kernel
private theorem lpChunk59_3_42 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 42 = (-15:ℤ) := by decide +kernel
private theorem lpChunk59_3_43 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_44 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_45 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_46 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_47 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_48 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_3_49 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 49 = (-11:ℤ) := by decide +kernel
private theorem lpChunk59_3_50 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 50 = (-15:ℤ) := by decide +kernel
private theorem lpChunk59_3_51 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_52 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_53 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_54 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_55 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_56 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 56 = (-11:ℤ) := by decide +kernel
private theorem lpChunk59_3_57 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_58 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_59 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_60 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 60 = (-16:ℤ) := by decide +kernel
private theorem lpChunk59_3_61 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_62 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_3_63 : lpSparseChunkValue tenOrbitShape59 lpCombo59_3 63 = (-12:ℤ) := by decide +kernel
private theorem lpAll59_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape59 lpCombo59_3 j.val = lpChunkClaim59_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk59_3_0
  · exact lpChunk59_3_1
  · exact lpChunk59_3_2
  · exact lpChunk59_3_3
  · exact lpChunk59_3_4
  · exact lpChunk59_3_5
  · exact lpChunk59_3_6
  · exact lpChunk59_3_7
  · exact lpChunk59_3_8
  · exact lpChunk59_3_9
  · exact lpChunk59_3_10
  · exact lpChunk59_3_11
  · exact lpChunk59_3_12
  · exact lpChunk59_3_13
  · exact lpChunk59_3_14
  · exact lpChunk59_3_15
  · exact lpChunk59_3_16
  · exact lpChunk59_3_17
  · exact lpChunk59_3_18
  · exact lpChunk59_3_19
  · exact lpChunk59_3_20
  · exact lpChunk59_3_21
  · exact lpChunk59_3_22
  · exact lpChunk59_3_23
  · exact lpChunk59_3_24
  · exact lpChunk59_3_25
  · exact lpChunk59_3_26
  · exact lpChunk59_3_27
  · exact lpChunk59_3_28
  · exact lpChunk59_3_29
  · exact lpChunk59_3_30
  · exact lpChunk59_3_31
  · exact lpChunk59_3_32
  · exact lpChunk59_3_33
  · exact lpChunk59_3_34
  · exact lpChunk59_3_35
  · exact lpChunk59_3_36
  · exact lpChunk59_3_37
  · exact lpChunk59_3_38
  · exact lpChunk59_3_39
  · exact lpChunk59_3_40
  · exact lpChunk59_3_41
  · exact lpChunk59_3_42
  · exact lpChunk59_3_43
  · exact lpChunk59_3_44
  · exact lpChunk59_3_45
  · exact lpChunk59_3_46
  · exact lpChunk59_3_47
  · exact lpChunk59_3_48
  · exact lpChunk59_3_49
  · exact lpChunk59_3_50
  · exact lpChunk59_3_51
  · exact lpChunk59_3_52
  · exact lpChunk59_3_53
  · exact lpChunk59_3_54
  · exact lpChunk59_3_55
  · exact lpChunk59_3_56
  · exact lpChunk59_3_57
  · exact lpChunk59_3_58
  · exact lpChunk59_3_59
  · exact lpChunk59_3_60
  · exact lpChunk59_3_61
  · exact lpChunk59_3_62
  · exact lpChunk59_3_63
def lpNode59_3 : ShapeUnsat 10 tenOrbitShape59 lpAssume59_3 := .leaf lpCombo59_3
  (lpPass_from_sparse_chunks tenOrbitShape59 (shapeKnown 10 tenOrbitShape59) lpAssume59_3 lpCombo59_3 (fun j => lpChunkClaim59_3[j]!)
    (by decide +kernel) lpAll59_3 (by decide +kernel))

#print axioms lpNode59_3

end UnionClosedBoundary.FiniteMask
