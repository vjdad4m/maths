import CardinalityTenOrbitCert97Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim97_6 : List ℤ := [0, 0, -4, 0, -5, 0, -3, 0, -5, 0, -3, 0, -3, 0, -16, 0, -4, 0, -11, 0, -11, 0, 0, 0, -12, 0, -4, 0, -4, 0, -11, 0, -5, 0, -12, 0, -12, 0, 0, 0, -11, 0, 0, 0, 0, 0, -10, 0, -13, 0, -7, 0, -9, 0, -5, 0, -10, 0, 0, 0, 0, 0, -10, -38]
private theorem lpChunk97_6_0 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_1 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_2 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk97_6_3 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_4 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 4 = (-5:ℤ) := by decide +kernel
private theorem lpChunk97_6_5 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_6 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_6_7 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_8 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 8 = (-5:ℤ) := by decide +kernel
private theorem lpChunk97_6_9 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_10 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_6_11 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_12 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_6_13 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_14 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 14 = (-16:ℤ) := by decide +kernel
private theorem lpChunk97_6_15 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_16 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk97_6_17 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_18 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 18 = (-11:ℤ) := by decide +kernel
private theorem lpChunk97_6_19 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_20 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 20 = (-11:ℤ) := by decide +kernel
private theorem lpChunk97_6_21 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_22 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_23 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_24 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 24 = (-12:ℤ) := by decide +kernel
private theorem lpChunk97_6_25 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_26 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 26 = (-4:ℤ) := by decide +kernel
private theorem lpChunk97_6_27 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_28 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk97_6_29 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_30 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 30 = (-11:ℤ) := by decide +kernel
private theorem lpChunk97_6_31 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_32 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk97_6_33 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_34 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk97_6_35 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_36 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 36 = (-12:ℤ) := by decide +kernel
private theorem lpChunk97_6_37 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_38 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_39 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_40 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 40 = (-11:ℤ) := by decide +kernel
private theorem lpChunk97_6_41 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_42 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_43 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_44 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_45 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_46 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 46 = (-10:ℤ) := by decide +kernel
private theorem lpChunk97_6_47 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_48 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk97_6_49 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_50 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 50 = (-7:ℤ) := by decide +kernel
private theorem lpChunk97_6_51 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_52 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 52 = (-9:ℤ) := by decide +kernel
private theorem lpChunk97_6_53 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_54 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk97_6_55 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_56 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 56 = (-10:ℤ) := by decide +kernel
private theorem lpChunk97_6_57 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_58 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_59 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_60 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_61 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_6_62 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 62 = (-10:ℤ) := by decide +kernel
private theorem lpChunk97_6_63 : lpSparseChunkValue tenOrbitShape97 lpCombo97_6 63 = (-38:ℤ) := by decide +kernel
private theorem lpAll97_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape97 lpCombo97_6 j.val = lpChunkClaim97_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk97_6_0
  · exact lpChunk97_6_1
  · exact lpChunk97_6_2
  · exact lpChunk97_6_3
  · exact lpChunk97_6_4
  · exact lpChunk97_6_5
  · exact lpChunk97_6_6
  · exact lpChunk97_6_7
  · exact lpChunk97_6_8
  · exact lpChunk97_6_9
  · exact lpChunk97_6_10
  · exact lpChunk97_6_11
  · exact lpChunk97_6_12
  · exact lpChunk97_6_13
  · exact lpChunk97_6_14
  · exact lpChunk97_6_15
  · exact lpChunk97_6_16
  · exact lpChunk97_6_17
  · exact lpChunk97_6_18
  · exact lpChunk97_6_19
  · exact lpChunk97_6_20
  · exact lpChunk97_6_21
  · exact lpChunk97_6_22
  · exact lpChunk97_6_23
  · exact lpChunk97_6_24
  · exact lpChunk97_6_25
  · exact lpChunk97_6_26
  · exact lpChunk97_6_27
  · exact lpChunk97_6_28
  · exact lpChunk97_6_29
  · exact lpChunk97_6_30
  · exact lpChunk97_6_31
  · exact lpChunk97_6_32
  · exact lpChunk97_6_33
  · exact lpChunk97_6_34
  · exact lpChunk97_6_35
  · exact lpChunk97_6_36
  · exact lpChunk97_6_37
  · exact lpChunk97_6_38
  · exact lpChunk97_6_39
  · exact lpChunk97_6_40
  · exact lpChunk97_6_41
  · exact lpChunk97_6_42
  · exact lpChunk97_6_43
  · exact lpChunk97_6_44
  · exact lpChunk97_6_45
  · exact lpChunk97_6_46
  · exact lpChunk97_6_47
  · exact lpChunk97_6_48
  · exact lpChunk97_6_49
  · exact lpChunk97_6_50
  · exact lpChunk97_6_51
  · exact lpChunk97_6_52
  · exact lpChunk97_6_53
  · exact lpChunk97_6_54
  · exact lpChunk97_6_55
  · exact lpChunk97_6_56
  · exact lpChunk97_6_57
  · exact lpChunk97_6_58
  · exact lpChunk97_6_59
  · exact lpChunk97_6_60
  · exact lpChunk97_6_61
  · exact lpChunk97_6_62
  · exact lpChunk97_6_63
def lpNode97_6 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_6 := .leaf lpCombo97_6
  (lpPass_from_sparse_chunks tenOrbitShape97 (shapeKnown 10 tenOrbitShape97) lpAssume97_6 lpCombo97_6 (fun j => lpChunkClaim97_6[j]!)
    (by decide +kernel) lpAll97_6 (by decide +kernel))

#print axioms lpNode97_6

end UnionClosedBoundary.FiniteMask
