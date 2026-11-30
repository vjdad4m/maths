import CardinalityTenOrbitCert67Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_11 : List ℤ := [0, -2, 0, -9, 0, -2, -1, -12, 0, -2, -1, -12, 0, -3, 0, -18, 0, -2, -1, -12, 0, 0, 0, -18, 0, 0, 0, -18, 0, 0, 0, -4, 0, -1, -1, -12, 0, -2, 0, -18, 0, 0, 0, -18, 0, 0, 0, -4, 0, 0, -2, -18, 0, 0, 0, -4, 0, 0, 0, -4, -1, 0, 0, -39]
private theorem lpChunk67_11_0 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_1 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_11_2 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_3 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 3 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_11_4 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_5 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_11_6 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_11_7 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 7 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_11_8 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_9 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_11_10 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_11_11 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_11_12 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_13 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 13 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_11_14 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_15 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 15 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_11_16 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_17 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_11_18 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_11_19 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 19 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_11_20 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_21 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_22 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_23 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 23 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_11_24 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_25 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_26 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_27 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 27 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_11_28 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_29 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_30 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_31 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 31 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_11_32 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_33 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_11_34 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 34 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_11_35 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 35 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_11_36 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_37 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 37 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_11_38 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_39 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 39 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_11_40 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_41 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_42 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_43 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 43 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_11_44 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_45 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_46 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_47 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 47 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_11_48 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_49 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_50 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_11_51 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 51 = (-18:ℤ) := by decide +kernel
private theorem lpChunk67_11_52 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_53 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_54 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_55 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 55 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_11_56 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_57 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_58 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_59 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_11_60 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_11_61 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_62 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_11_63 : lpSparseChunkValue tenOrbitShape67 lpCombo67_11 63 = (-39:ℤ) := by decide +kernel
private theorem lpAll67_11 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape67 lpCombo67_11 j.val = lpChunkClaim67_11[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_11_0
  · exact lpChunk67_11_1
  · exact lpChunk67_11_2
  · exact lpChunk67_11_3
  · exact lpChunk67_11_4
  · exact lpChunk67_11_5
  · exact lpChunk67_11_6
  · exact lpChunk67_11_7
  · exact lpChunk67_11_8
  · exact lpChunk67_11_9
  · exact lpChunk67_11_10
  · exact lpChunk67_11_11
  · exact lpChunk67_11_12
  · exact lpChunk67_11_13
  · exact lpChunk67_11_14
  · exact lpChunk67_11_15
  · exact lpChunk67_11_16
  · exact lpChunk67_11_17
  · exact lpChunk67_11_18
  · exact lpChunk67_11_19
  · exact lpChunk67_11_20
  · exact lpChunk67_11_21
  · exact lpChunk67_11_22
  · exact lpChunk67_11_23
  · exact lpChunk67_11_24
  · exact lpChunk67_11_25
  · exact lpChunk67_11_26
  · exact lpChunk67_11_27
  · exact lpChunk67_11_28
  · exact lpChunk67_11_29
  · exact lpChunk67_11_30
  · exact lpChunk67_11_31
  · exact lpChunk67_11_32
  · exact lpChunk67_11_33
  · exact lpChunk67_11_34
  · exact lpChunk67_11_35
  · exact lpChunk67_11_36
  · exact lpChunk67_11_37
  · exact lpChunk67_11_38
  · exact lpChunk67_11_39
  · exact lpChunk67_11_40
  · exact lpChunk67_11_41
  · exact lpChunk67_11_42
  · exact lpChunk67_11_43
  · exact lpChunk67_11_44
  · exact lpChunk67_11_45
  · exact lpChunk67_11_46
  · exact lpChunk67_11_47
  · exact lpChunk67_11_48
  · exact lpChunk67_11_49
  · exact lpChunk67_11_50
  · exact lpChunk67_11_51
  · exact lpChunk67_11_52
  · exact lpChunk67_11_53
  · exact lpChunk67_11_54
  · exact lpChunk67_11_55
  · exact lpChunk67_11_56
  · exact lpChunk67_11_57
  · exact lpChunk67_11_58
  · exact lpChunk67_11_59
  · exact lpChunk67_11_60
  · exact lpChunk67_11_61
  · exact lpChunk67_11_62
  · exact lpChunk67_11_63
def lpNode67_11 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_11 := .leaf lpCombo67_11
  (lpPass_from_sparse_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_11 lpCombo67_11 (fun j => lpChunkClaim67_11[j]!)
    (by decide +kernel) lpAll67_11 (by decide +kernel))

#print axioms lpNode67_11

end UnionClosedBoundary.FiniteMask
