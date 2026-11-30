import CardinalityTenOrbitCert67Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_7 : List ℤ := [-4, -13, -14, -12, -13, -12, -12, -4, -13, -12, -12, -4, -12, -4, -4, 0, -13, -12, -12, -4, -12, -4, -4, 0, -12, -4, -4, 0, -4, 0, 0, 0, -14, -12, -12, -4, -12, -4, -4, 0, -12, -4, -4, -1, -4, 0, 0, 0, -11, -4, -4, 0, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk67_7_0 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_1 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 1 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_7_2 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 2 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_7_3 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 3 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_4 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_7_5 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_6 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 6 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_7 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 7 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_8 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 8 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_7_9 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 9 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_10 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_11 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 11 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_12 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_13 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 13 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_14 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 14 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_15 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_16 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 16 = (-13:ℤ) := by decide +kernel
private theorem lpChunk67_7_17 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 17 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_18 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 18 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_19 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 19 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_20 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 20 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_21 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 21 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_22 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 22 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_23 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_24 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 24 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_25 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 25 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_26 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 26 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_27 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_28 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_29 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_30 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_31 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_32 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 32 = (-14:ℤ) := by decide +kernel
private theorem lpChunk67_7_33 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 33 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_34 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_35 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 35 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_36 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 36 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_37 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_38 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_39 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_40 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 40 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_7_41 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_42 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_43 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_7_44 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 44 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_45 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_46 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_47 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_48 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_7_49 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 49 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_50 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_51 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_52 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_53 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_54 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_55 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_56 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 56 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_7_57 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_58 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_59 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_60 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_61 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_62 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_7_63 : lpSparseChunkValue tenOrbitShape67 lpCombo67_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll67_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape67 lpCombo67_7 j.val = lpChunkClaim67_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_7_0
  · exact lpChunk67_7_1
  · exact lpChunk67_7_2
  · exact lpChunk67_7_3
  · exact lpChunk67_7_4
  · exact lpChunk67_7_5
  · exact lpChunk67_7_6
  · exact lpChunk67_7_7
  · exact lpChunk67_7_8
  · exact lpChunk67_7_9
  · exact lpChunk67_7_10
  · exact lpChunk67_7_11
  · exact lpChunk67_7_12
  · exact lpChunk67_7_13
  · exact lpChunk67_7_14
  · exact lpChunk67_7_15
  · exact lpChunk67_7_16
  · exact lpChunk67_7_17
  · exact lpChunk67_7_18
  · exact lpChunk67_7_19
  · exact lpChunk67_7_20
  · exact lpChunk67_7_21
  · exact lpChunk67_7_22
  · exact lpChunk67_7_23
  · exact lpChunk67_7_24
  · exact lpChunk67_7_25
  · exact lpChunk67_7_26
  · exact lpChunk67_7_27
  · exact lpChunk67_7_28
  · exact lpChunk67_7_29
  · exact lpChunk67_7_30
  · exact lpChunk67_7_31
  · exact lpChunk67_7_32
  · exact lpChunk67_7_33
  · exact lpChunk67_7_34
  · exact lpChunk67_7_35
  · exact lpChunk67_7_36
  · exact lpChunk67_7_37
  · exact lpChunk67_7_38
  · exact lpChunk67_7_39
  · exact lpChunk67_7_40
  · exact lpChunk67_7_41
  · exact lpChunk67_7_42
  · exact lpChunk67_7_43
  · exact lpChunk67_7_44
  · exact lpChunk67_7_45
  · exact lpChunk67_7_46
  · exact lpChunk67_7_47
  · exact lpChunk67_7_48
  · exact lpChunk67_7_49
  · exact lpChunk67_7_50
  · exact lpChunk67_7_51
  · exact lpChunk67_7_52
  · exact lpChunk67_7_53
  · exact lpChunk67_7_54
  · exact lpChunk67_7_55
  · exact lpChunk67_7_56
  · exact lpChunk67_7_57
  · exact lpChunk67_7_58
  · exact lpChunk67_7_59
  · exact lpChunk67_7_60
  · exact lpChunk67_7_61
  · exact lpChunk67_7_62
  · exact lpChunk67_7_63
def lpNode67_7 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_7 := .leaf lpCombo67_7
  (lpPass_from_sparse_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_7 lpCombo67_7 (fun j => lpChunkClaim67_7[j]!)
    (by decide +kernel) lpAll67_7 (by decide +kernel))

#print axioms lpNode67_7

end UnionClosedBoundary.FiniteMask
