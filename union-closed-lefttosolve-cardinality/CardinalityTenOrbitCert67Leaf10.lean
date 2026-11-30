import CardinalityTenOrbitCert67Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_10 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, -3, -3, 0, 0, 0, 0, 0, -11, -3, -3, 0, -11, -3, -3, 0, -49, -12, -9, -5, 0, 0, 0, 0, -11, -3, -3, 0, -11, -3, -3, 0, -49, -9, -9, -5, -11, -3, -3, 0, -39, -9, -9, -5, -49, -9, -9, -5, -87, -26, -26, -97]
private theorem lpChunk67_10_0 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_1 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_2 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_3 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_4 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_5 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_6 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_7 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_8 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_9 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_10 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_11 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_12 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 12 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_10_13 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 13 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_14 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 14 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_15 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_16 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_17 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_18 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_19 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_20 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 20 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_10_21 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 21 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_22 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 22 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_23 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_24 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 24 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_10_25 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_26 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 26 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_27 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_28 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 28 = (-49:ℤ) := by decide +kernel
private theorem lpChunk67_10_29 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 29 = (-12:ℤ) := by decide +kernel
private theorem lpChunk67_10_30 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 30 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_31 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 31 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_10_32 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_33 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_34 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_35 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_36 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 36 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_10_37 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_38 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_39 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_40 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 40 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_10_41 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 41 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_42 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_43 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_44 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 44 = (-49:ℤ) := by decide +kernel
private theorem lpChunk67_10_45 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 45 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_46 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 46 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_47 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 47 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_10_48 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk67_10_49 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_50 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_10_51 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_10_52 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 52 = (-39:ℤ) := by decide +kernel
private theorem lpChunk67_10_53 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 53 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_54 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 54 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_55 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 55 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_10_56 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 56 = (-49:ℤ) := by decide +kernel
private theorem lpChunk67_10_57 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_58 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 58 = (-9:ℤ) := by decide +kernel
private theorem lpChunk67_10_59 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk67_10_60 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 60 = (-87:ℤ) := by decide +kernel
private theorem lpChunk67_10_61 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 61 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_10_62 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 62 = (-26:ℤ) := by decide +kernel
private theorem lpChunk67_10_63 : lpSparseChunkValue tenOrbitShape67 lpCombo67_10 63 = (-97:ℤ) := by decide +kernel
private theorem lpAll67_10 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape67 lpCombo67_10 j.val = lpChunkClaim67_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_10_0
  · exact lpChunk67_10_1
  · exact lpChunk67_10_2
  · exact lpChunk67_10_3
  · exact lpChunk67_10_4
  · exact lpChunk67_10_5
  · exact lpChunk67_10_6
  · exact lpChunk67_10_7
  · exact lpChunk67_10_8
  · exact lpChunk67_10_9
  · exact lpChunk67_10_10
  · exact lpChunk67_10_11
  · exact lpChunk67_10_12
  · exact lpChunk67_10_13
  · exact lpChunk67_10_14
  · exact lpChunk67_10_15
  · exact lpChunk67_10_16
  · exact lpChunk67_10_17
  · exact lpChunk67_10_18
  · exact lpChunk67_10_19
  · exact lpChunk67_10_20
  · exact lpChunk67_10_21
  · exact lpChunk67_10_22
  · exact lpChunk67_10_23
  · exact lpChunk67_10_24
  · exact lpChunk67_10_25
  · exact lpChunk67_10_26
  · exact lpChunk67_10_27
  · exact lpChunk67_10_28
  · exact lpChunk67_10_29
  · exact lpChunk67_10_30
  · exact lpChunk67_10_31
  · exact lpChunk67_10_32
  · exact lpChunk67_10_33
  · exact lpChunk67_10_34
  · exact lpChunk67_10_35
  · exact lpChunk67_10_36
  · exact lpChunk67_10_37
  · exact lpChunk67_10_38
  · exact lpChunk67_10_39
  · exact lpChunk67_10_40
  · exact lpChunk67_10_41
  · exact lpChunk67_10_42
  · exact lpChunk67_10_43
  · exact lpChunk67_10_44
  · exact lpChunk67_10_45
  · exact lpChunk67_10_46
  · exact lpChunk67_10_47
  · exact lpChunk67_10_48
  · exact lpChunk67_10_49
  · exact lpChunk67_10_50
  · exact lpChunk67_10_51
  · exact lpChunk67_10_52
  · exact lpChunk67_10_53
  · exact lpChunk67_10_54
  · exact lpChunk67_10_55
  · exact lpChunk67_10_56
  · exact lpChunk67_10_57
  · exact lpChunk67_10_58
  · exact lpChunk67_10_59
  · exact lpChunk67_10_60
  · exact lpChunk67_10_61
  · exact lpChunk67_10_62
  · exact lpChunk67_10_63
def lpNode67_10 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_10 := .leaf lpCombo67_10
  (lpPass_from_sparse_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_10 lpCombo67_10 (fun j => lpChunkClaim67_10[j]!)
    (by decide +kernel) lpAll67_10 (by decide +kernel))

#print axioms lpNode67_10

end UnionClosedBoundary.FiniteMask
