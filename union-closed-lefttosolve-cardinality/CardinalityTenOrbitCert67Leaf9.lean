import CardinalityTenOrbitCert67Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_9 : List ℤ := [-1, -5, -6, -9, -4, -9, -9, -5, -7, -9, -9, -5, -9, -5, -5, -8, -4, -6, -6, -5, -6, -5, -5, -2, -6, -5, -5, -4, -5, -2, -3, -3, -1, -4, -4, -5, -4, -5, -5, -2, -4, -5, -5, -2, -5, -2, -2, -1, -2, -2, -2, -1, -2, -1, -1, 0, -2, -1, -1, 0, -1, 0, 0, -3]
private theorem lpChunk67_9_0 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_1 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_2 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_9_3 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 3 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_9_4 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_5 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 5 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_9_6 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_9_7 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 7 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_8 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_9_9 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 9 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_9_10 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 10 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_9_11 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 11 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_12 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 12 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_9_13 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 13 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_14 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_15 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 15 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_9_16 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_17 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 17 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_9_18 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 18 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_9_19 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 19 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_20 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_9_21 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_22 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_23 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 23 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_24 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_9_25 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_26 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 26 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_27 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 27 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_28 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_29 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_30 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_9_31 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 31 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_9_32 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_33 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 33 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_34 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 34 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_35 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 35 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_36 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_37 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 37 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_38 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 38 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_39 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 39 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_40 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_9_41 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 41 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_42 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_43 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_44 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_9_45 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_46 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_47 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 47 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_48 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_49 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_50 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_51 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_52 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_53 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 53 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_54 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_55 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_9_56 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_9_57 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 57 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_58 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_59 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_9_60 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk67_9_61 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_9_62 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_9_63 : lpSparseChunkValue tenOrbitShape67 lpCombo67_9 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll67_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape67 lpCombo67_9 j.val = lpChunkClaim67_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_9_0
  · exact lpChunk67_9_1
  · exact lpChunk67_9_2
  · exact lpChunk67_9_3
  · exact lpChunk67_9_4
  · exact lpChunk67_9_5
  · exact lpChunk67_9_6
  · exact lpChunk67_9_7
  · exact lpChunk67_9_8
  · exact lpChunk67_9_9
  · exact lpChunk67_9_10
  · exact lpChunk67_9_11
  · exact lpChunk67_9_12
  · exact lpChunk67_9_13
  · exact lpChunk67_9_14
  · exact lpChunk67_9_15
  · exact lpChunk67_9_16
  · exact lpChunk67_9_17
  · exact lpChunk67_9_18
  · exact lpChunk67_9_19
  · exact lpChunk67_9_20
  · exact lpChunk67_9_21
  · exact lpChunk67_9_22
  · exact lpChunk67_9_23
  · exact lpChunk67_9_24
  · exact lpChunk67_9_25
  · exact lpChunk67_9_26
  · exact lpChunk67_9_27
  · exact lpChunk67_9_28
  · exact lpChunk67_9_29
  · exact lpChunk67_9_30
  · exact lpChunk67_9_31
  · exact lpChunk67_9_32
  · exact lpChunk67_9_33
  · exact lpChunk67_9_34
  · exact lpChunk67_9_35
  · exact lpChunk67_9_36
  · exact lpChunk67_9_37
  · exact lpChunk67_9_38
  · exact lpChunk67_9_39
  · exact lpChunk67_9_40
  · exact lpChunk67_9_41
  · exact lpChunk67_9_42
  · exact lpChunk67_9_43
  · exact lpChunk67_9_44
  · exact lpChunk67_9_45
  · exact lpChunk67_9_46
  · exact lpChunk67_9_47
  · exact lpChunk67_9_48
  · exact lpChunk67_9_49
  · exact lpChunk67_9_50
  · exact lpChunk67_9_51
  · exact lpChunk67_9_52
  · exact lpChunk67_9_53
  · exact lpChunk67_9_54
  · exact lpChunk67_9_55
  · exact lpChunk67_9_56
  · exact lpChunk67_9_57
  · exact lpChunk67_9_58
  · exact lpChunk67_9_59
  · exact lpChunk67_9_60
  · exact lpChunk67_9_61
  · exact lpChunk67_9_62
  · exact lpChunk67_9_63
def lpNode67_9 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_9 := .leaf lpCombo67_9
  (lpPass_from_sparse_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_9 lpCombo67_9 (fun j => lpChunkClaim67_9[j]!)
    (by decide +kernel) lpAll67_9 (by decide +kernel))

#print axioms lpNode67_9

end UnionClosedBoundary.FiniteMask
