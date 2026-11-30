import CardinalityTenOrbitCert59Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim59_4 : List ℤ := [0, -5, -3, -28, 0, 0, 0, 0, 0, -5, 0, -2, 0, 0, 0, 0, -1, -11, -9, -24, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -7, -9, -24, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, -13, -9, -12, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -17]
private theorem lpChunk59_4_0 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_1 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk59_4_2 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk59_4_3 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 3 = (-28:ℤ) := by decide +kernel
private theorem lpChunk59_4_4 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_5 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_6 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_7 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_8 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_9 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 9 = (-5:ℤ) := by decide +kernel
private theorem lpChunk59_4_10 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_11 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_4_12 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_13 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_14 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_15 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_16 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk59_4_17 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 17 = (-11:ℤ) := by decide +kernel
private theorem lpChunk59_4_18 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk59_4_19 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 19 = (-24:ℤ) := by decide +kernel
private theorem lpChunk59_4_20 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_21 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_22 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_23 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_24 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_25 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_26 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_27 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk59_4_28 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_29 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_30 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_31 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_32 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_33 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 33 = (-7:ℤ) := by decide +kernel
private theorem lpChunk59_4_34 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 34 = (-9:ℤ) := by decide +kernel
private theorem lpChunk59_4_35 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 35 = (-24:ℤ) := by decide +kernel
private theorem lpChunk59_4_36 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_37 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_38 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_39 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_40 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_41 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_42 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_43 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk59_4_44 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_45 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_46 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_47 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_48 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk59_4_49 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 49 = (-13:ℤ) := by decide +kernel
private theorem lpChunk59_4_50 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 50 = (-9:ℤ) := by decide +kernel
private theorem lpChunk59_4_51 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 51 = (-12:ℤ) := by decide +kernel
private theorem lpChunk59_4_52 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_53 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_54 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_55 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_56 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_57 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_58 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_59 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk59_4_60 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_61 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_62 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk59_4_63 : lpSparseChunkValue tenOrbitShape59 lpCombo59_4 63 = (-17:ℤ) := by decide +kernel
private theorem lpAll59_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape59 lpCombo59_4 j.val = lpChunkClaim59_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk59_4_0
  · exact lpChunk59_4_1
  · exact lpChunk59_4_2
  · exact lpChunk59_4_3
  · exact lpChunk59_4_4
  · exact lpChunk59_4_5
  · exact lpChunk59_4_6
  · exact lpChunk59_4_7
  · exact lpChunk59_4_8
  · exact lpChunk59_4_9
  · exact lpChunk59_4_10
  · exact lpChunk59_4_11
  · exact lpChunk59_4_12
  · exact lpChunk59_4_13
  · exact lpChunk59_4_14
  · exact lpChunk59_4_15
  · exact lpChunk59_4_16
  · exact lpChunk59_4_17
  · exact lpChunk59_4_18
  · exact lpChunk59_4_19
  · exact lpChunk59_4_20
  · exact lpChunk59_4_21
  · exact lpChunk59_4_22
  · exact lpChunk59_4_23
  · exact lpChunk59_4_24
  · exact lpChunk59_4_25
  · exact lpChunk59_4_26
  · exact lpChunk59_4_27
  · exact lpChunk59_4_28
  · exact lpChunk59_4_29
  · exact lpChunk59_4_30
  · exact lpChunk59_4_31
  · exact lpChunk59_4_32
  · exact lpChunk59_4_33
  · exact lpChunk59_4_34
  · exact lpChunk59_4_35
  · exact lpChunk59_4_36
  · exact lpChunk59_4_37
  · exact lpChunk59_4_38
  · exact lpChunk59_4_39
  · exact lpChunk59_4_40
  · exact lpChunk59_4_41
  · exact lpChunk59_4_42
  · exact lpChunk59_4_43
  · exact lpChunk59_4_44
  · exact lpChunk59_4_45
  · exact lpChunk59_4_46
  · exact lpChunk59_4_47
  · exact lpChunk59_4_48
  · exact lpChunk59_4_49
  · exact lpChunk59_4_50
  · exact lpChunk59_4_51
  · exact lpChunk59_4_52
  · exact lpChunk59_4_53
  · exact lpChunk59_4_54
  · exact lpChunk59_4_55
  · exact lpChunk59_4_56
  · exact lpChunk59_4_57
  · exact lpChunk59_4_58
  · exact lpChunk59_4_59
  · exact lpChunk59_4_60
  · exact lpChunk59_4_61
  · exact lpChunk59_4_62
  · exact lpChunk59_4_63
def lpNode59_4 : ShapeUnsat 10 tenOrbitShape59 lpAssume59_4 := .leaf lpCombo59_4
  (lpPass_from_sparse_chunks tenOrbitShape59 (shapeKnown 10 tenOrbitShape59) lpAssume59_4 lpCombo59_4 (fun j => lpChunkClaim59_4[j]!)
    (by decide +kernel) lpAll59_4 (by decide +kernel))

#print axioms lpNode59_4

end UnionClosedBoundary.FiniteMask
