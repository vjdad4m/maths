import CardinalityTenOrbitCert67Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim67_8 : List ℤ := [0, 0, 0, -10, 0, -10, -10, -21, 0, -2, -2, -7, -2, -7, -8, -25, 0, -2, -2, -7, -2, -8, -7, -25, 0, -3, -3, -2, -3, -2, -2, -6, 0, -2, -2, -7, -2, -7, -8, -25, 0, -3, -3, -2, -3, -2, -2, -6, 0, -3, -3, -2, -3, -2, -2, -6, 0, -4, -4, 0, -4, 0, -2, -45]
private theorem lpChunk67_8_0 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_1 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_2 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_3 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 3 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_8_4 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_5 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 5 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_8_6 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 6 = (-10:ℤ) := by decide +kernel
private theorem lpChunk67_8_7 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 7 = (-21:ℤ) := by decide +kernel
private theorem lpChunk67_8_8 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_9 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_10 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_11 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 11 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_8_12 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_13 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_8_14 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_8_15 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 15 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_8_16 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_17 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_18 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_19 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 19 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_8_20 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_21 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 21 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_8_22 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 22 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_8_23 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 23 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_8_24 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_25 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_26 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 26 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_27 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 27 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_28 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 28 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_29 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_30 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_31 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 31 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_8_32 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_33 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_34 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 34 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_35 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 35 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_8_36 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_37 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 37 = (-7:ℤ) := by decide +kernel
private theorem lpChunk67_8_38 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk67_8_39 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 39 = (-25:ℤ) := by decide +kernel
private theorem lpChunk67_8_40 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_41 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 41 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_42 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_43 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 43 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_44 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 44 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_45 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_46 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_47 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 47 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_8_48 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_49 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_50 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_51 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 51 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_52 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 52 = (-3:ℤ) := by decide +kernel
private theorem lpChunk67_8_53 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_54 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_55 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 55 = (-6:ℤ) := by decide +kernel
private theorem lpChunk67_8_56 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_57 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_8_58 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 58 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_8_59 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_60 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk67_8_61 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk67_8_62 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk67_8_63 : lpSparseChunkValue tenOrbitShape67 lpCombo67_8 63 = (-45:ℤ) := by decide +kernel
private theorem lpAll67_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape67 lpCombo67_8 j.val = lpChunkClaim67_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk67_8_0
  · exact lpChunk67_8_1
  · exact lpChunk67_8_2
  · exact lpChunk67_8_3
  · exact lpChunk67_8_4
  · exact lpChunk67_8_5
  · exact lpChunk67_8_6
  · exact lpChunk67_8_7
  · exact lpChunk67_8_8
  · exact lpChunk67_8_9
  · exact lpChunk67_8_10
  · exact lpChunk67_8_11
  · exact lpChunk67_8_12
  · exact lpChunk67_8_13
  · exact lpChunk67_8_14
  · exact lpChunk67_8_15
  · exact lpChunk67_8_16
  · exact lpChunk67_8_17
  · exact lpChunk67_8_18
  · exact lpChunk67_8_19
  · exact lpChunk67_8_20
  · exact lpChunk67_8_21
  · exact lpChunk67_8_22
  · exact lpChunk67_8_23
  · exact lpChunk67_8_24
  · exact lpChunk67_8_25
  · exact lpChunk67_8_26
  · exact lpChunk67_8_27
  · exact lpChunk67_8_28
  · exact lpChunk67_8_29
  · exact lpChunk67_8_30
  · exact lpChunk67_8_31
  · exact lpChunk67_8_32
  · exact lpChunk67_8_33
  · exact lpChunk67_8_34
  · exact lpChunk67_8_35
  · exact lpChunk67_8_36
  · exact lpChunk67_8_37
  · exact lpChunk67_8_38
  · exact lpChunk67_8_39
  · exact lpChunk67_8_40
  · exact lpChunk67_8_41
  · exact lpChunk67_8_42
  · exact lpChunk67_8_43
  · exact lpChunk67_8_44
  · exact lpChunk67_8_45
  · exact lpChunk67_8_46
  · exact lpChunk67_8_47
  · exact lpChunk67_8_48
  · exact lpChunk67_8_49
  · exact lpChunk67_8_50
  · exact lpChunk67_8_51
  · exact lpChunk67_8_52
  · exact lpChunk67_8_53
  · exact lpChunk67_8_54
  · exact lpChunk67_8_55
  · exact lpChunk67_8_56
  · exact lpChunk67_8_57
  · exact lpChunk67_8_58
  · exact lpChunk67_8_59
  · exact lpChunk67_8_60
  · exact lpChunk67_8_61
  · exact lpChunk67_8_62
  · exact lpChunk67_8_63
def lpNode67_8 : ShapeUnsat 10 tenOrbitShape67 lpAssume67_8 := .leaf lpCombo67_8
  (lpPass_from_sparse_chunks tenOrbitShape67 (shapeKnown 10 tenOrbitShape67) lpAssume67_8 lpCombo67_8 (fun j => lpChunkClaim67_8[j]!)
    (by decide +kernel) lpAll67_8 (by decide +kernel))

#print axioms lpNode67_8

end UnionClosedBoundary.FiniteMask
