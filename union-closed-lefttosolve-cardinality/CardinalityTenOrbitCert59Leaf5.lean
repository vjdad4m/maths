import CardinalityTenOrbitCert59Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim59_5 : List ℤ := [0, -2, 0, -18, 0, 0, 0, 0, -2, -35, -9, -36, 0, 0, 0, 0, 0, -2, 0, -19, 0, 0, 0, 0, -3, -12, -9, -11, 0, 0, 0, 0, 0, -2, 0, -19, 0, 0, 0, 0, -3, -13, -8, -11, 0, 0, 0, 0, 0, -2, 0, -6, 0, 0, 0, 0, -2, -10, -6, -5, -4, 0, -7, -20]
private theorem lpChunk59_5_0 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_1 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_5_2 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_3 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 3 = (-18:ℤ) := by decide +kernel
private theorem lpChunk59_5_4 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_5 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_6 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_7 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_8 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_5_9 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 9 = (-35:ℤ) := by decide +kernel
private theorem lpChunk59_5_10 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 10 = (-9:ℤ) := by decide +kernel
private theorem lpChunk59_5_11 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 11 = (-36:ℤ) := by decide +kernel
private theorem lpChunk59_5_12 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_13 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_14 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_15 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_16 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_17 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_5_18 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_19 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 19 = (-19:ℤ) := by decide +kernel
private theorem lpChunk59_5_20 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_21 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_22 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_23 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_24 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_5_25 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 25 = (-12:ℤ) := by decide +kernel
private theorem lpChunk59_5_26 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 26 = (-9:ℤ) := by decide +kernel
private theorem lpChunk59_5_27 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 27 = (-11:ℤ) := by decide +kernel
private theorem lpChunk59_5_28 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_29 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_30 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_31 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_32 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_33 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_5_34 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_35 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 35 = (-19:ℤ) := by decide +kernel
private theorem lpChunk59_5_36 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_37 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_38 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_39 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_40 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_5_41 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 41 = (-13:ℤ) := by decide +kernel
private theorem lpChunk59_5_42 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk59_5_43 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 43 = (-11:ℤ) := by decide +kernel
private theorem lpChunk59_5_44 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_45 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_46 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_47 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_48 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_49 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_5_50 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_51 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 51 = (-6:ℤ) := by decide +kernel
private theorem lpChunk59_5_52 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_53 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_54 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_55 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_56 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_5_57 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 57 = (-10:ℤ) := by decide +kernel
private theorem lpChunk59_5_58 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 58 = (-6:ℤ) := by decide +kernel
private theorem lpChunk59_5_59 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk59_5_60 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk59_5_61 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_5_62 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 62 = (-7:ℤ) := by decide +kernel
private theorem lpChunk59_5_63 : lpSparseChunkValue tenOrbitShape59 lpCombo59_5 63 = (-20:ℤ) := by decide +kernel
private theorem lpAll59_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape59 lpCombo59_5 j.val = lpChunkClaim59_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk59_5_0
  · exact lpChunk59_5_1
  · exact lpChunk59_5_2
  · exact lpChunk59_5_3
  · exact lpChunk59_5_4
  · exact lpChunk59_5_5
  · exact lpChunk59_5_6
  · exact lpChunk59_5_7
  · exact lpChunk59_5_8
  · exact lpChunk59_5_9
  · exact lpChunk59_5_10
  · exact lpChunk59_5_11
  · exact lpChunk59_5_12
  · exact lpChunk59_5_13
  · exact lpChunk59_5_14
  · exact lpChunk59_5_15
  · exact lpChunk59_5_16
  · exact lpChunk59_5_17
  · exact lpChunk59_5_18
  · exact lpChunk59_5_19
  · exact lpChunk59_5_20
  · exact lpChunk59_5_21
  · exact lpChunk59_5_22
  · exact lpChunk59_5_23
  · exact lpChunk59_5_24
  · exact lpChunk59_5_25
  · exact lpChunk59_5_26
  · exact lpChunk59_5_27
  · exact lpChunk59_5_28
  · exact lpChunk59_5_29
  · exact lpChunk59_5_30
  · exact lpChunk59_5_31
  · exact lpChunk59_5_32
  · exact lpChunk59_5_33
  · exact lpChunk59_5_34
  · exact lpChunk59_5_35
  · exact lpChunk59_5_36
  · exact lpChunk59_5_37
  · exact lpChunk59_5_38
  · exact lpChunk59_5_39
  · exact lpChunk59_5_40
  · exact lpChunk59_5_41
  · exact lpChunk59_5_42
  · exact lpChunk59_5_43
  · exact lpChunk59_5_44
  · exact lpChunk59_5_45
  · exact lpChunk59_5_46
  · exact lpChunk59_5_47
  · exact lpChunk59_5_48
  · exact lpChunk59_5_49
  · exact lpChunk59_5_50
  · exact lpChunk59_5_51
  · exact lpChunk59_5_52
  · exact lpChunk59_5_53
  · exact lpChunk59_5_54
  · exact lpChunk59_5_55
  · exact lpChunk59_5_56
  · exact lpChunk59_5_57
  · exact lpChunk59_5_58
  · exact lpChunk59_5_59
  · exact lpChunk59_5_60
  · exact lpChunk59_5_61
  · exact lpChunk59_5_62
  · exact lpChunk59_5_63
def lpNode59_5 : ShapeUnsat 10 tenOrbitShape59 lpAssume59_5 := .leaf lpCombo59_5
  (lpPass_from_sparse_chunks tenOrbitShape59 (shapeKnown 10 tenOrbitShape59) lpAssume59_5 lpCombo59_5 (fun j => lpChunkClaim59_5[j]!)
    (by decide +kernel) lpAll59_5 (by decide +kernel))

#print axioms lpNode59_5

end UnionClosedBoundary.FiniteMask
