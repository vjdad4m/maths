import CardinalityTenOrbitCert97Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim97_7 : List ℤ := [-4, 0, -15, 0, 0, 0, -7, 0, -6, 0, -24, 0, -1, 0, -8, 0, -6, 0, -24, 0, -1, 0, -8, 0, -9, 0, -21, 0, -2, 0, -8, 0, -5, 0, -24, 0, -1, 0, -8, 0, -9, 0, -21, 0, -2, 0, -8, 0, -9, 0, -21, 0, -2, 0, -8, 0, -8, 0, -20, 0, -1, 0, -4, -5]
private theorem lpChunk97_7_0 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk97_7_1 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_2 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 2 = (-15:ℤ) := by decide +kernel
private theorem lpChunk97_7_3 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_4 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_5 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_6 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 6 = (-7:ℤ) := by decide +kernel
private theorem lpChunk97_7_7 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_8 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 8 = (-6:ℤ) := by decide +kernel
private theorem lpChunk97_7_9 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_10 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 10 = (-24:ℤ) := by decide +kernel
private theorem lpChunk97_7_11 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_12 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk97_7_13 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_14 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_15 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_16 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 16 = (-6:ℤ) := by decide +kernel
private theorem lpChunk97_7_17 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_18 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 18 = (-24:ℤ) := by decide +kernel
private theorem lpChunk97_7_19 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_20 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk97_7_21 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_22 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 22 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_23 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_24 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 24 = (-9:ℤ) := by decide +kernel
private theorem lpChunk97_7_25 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_26 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 26 = (-21:ℤ) := by decide +kernel
private theorem lpChunk97_7_27 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_28 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk97_7_29 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_30 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 30 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_31 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_32 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk97_7_33 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_34 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 34 = (-24:ℤ) := by decide +kernel
private theorem lpChunk97_7_35 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_36 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 36 = (-1:ℤ) := by decide +kernel
private theorem lpChunk97_7_37 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_38 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_39 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_40 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk97_7_41 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_42 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 42 = (-21:ℤ) := by decide +kernel
private theorem lpChunk97_7_43 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_44 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk97_7_45 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_46 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 46 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_47 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_48 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 48 = (-9:ℤ) := by decide +kernel
private theorem lpChunk97_7_49 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_50 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 50 = (-21:ℤ) := by decide +kernel
private theorem lpChunk97_7_51 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_52 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk97_7_53 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_54 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 54 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_55 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_56 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 56 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_7_57 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_58 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 58 = (-20:ℤ) := by decide +kernel
private theorem lpChunk97_7_59 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_60 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk97_7_61 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_7_62 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk97_7_63 : lpSparseChunkValue tenOrbitShape97 lpCombo97_7 63 = (-5:ℤ) := by decide +kernel
private theorem lpAll97_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape97 lpCombo97_7 j.val = lpChunkClaim97_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk97_7_0
  · exact lpChunk97_7_1
  · exact lpChunk97_7_2
  · exact lpChunk97_7_3
  · exact lpChunk97_7_4
  · exact lpChunk97_7_5
  · exact lpChunk97_7_6
  · exact lpChunk97_7_7
  · exact lpChunk97_7_8
  · exact lpChunk97_7_9
  · exact lpChunk97_7_10
  · exact lpChunk97_7_11
  · exact lpChunk97_7_12
  · exact lpChunk97_7_13
  · exact lpChunk97_7_14
  · exact lpChunk97_7_15
  · exact lpChunk97_7_16
  · exact lpChunk97_7_17
  · exact lpChunk97_7_18
  · exact lpChunk97_7_19
  · exact lpChunk97_7_20
  · exact lpChunk97_7_21
  · exact lpChunk97_7_22
  · exact lpChunk97_7_23
  · exact lpChunk97_7_24
  · exact lpChunk97_7_25
  · exact lpChunk97_7_26
  · exact lpChunk97_7_27
  · exact lpChunk97_7_28
  · exact lpChunk97_7_29
  · exact lpChunk97_7_30
  · exact lpChunk97_7_31
  · exact lpChunk97_7_32
  · exact lpChunk97_7_33
  · exact lpChunk97_7_34
  · exact lpChunk97_7_35
  · exact lpChunk97_7_36
  · exact lpChunk97_7_37
  · exact lpChunk97_7_38
  · exact lpChunk97_7_39
  · exact lpChunk97_7_40
  · exact lpChunk97_7_41
  · exact lpChunk97_7_42
  · exact lpChunk97_7_43
  · exact lpChunk97_7_44
  · exact lpChunk97_7_45
  · exact lpChunk97_7_46
  · exact lpChunk97_7_47
  · exact lpChunk97_7_48
  · exact lpChunk97_7_49
  · exact lpChunk97_7_50
  · exact lpChunk97_7_51
  · exact lpChunk97_7_52
  · exact lpChunk97_7_53
  · exact lpChunk97_7_54
  · exact lpChunk97_7_55
  · exact lpChunk97_7_56
  · exact lpChunk97_7_57
  · exact lpChunk97_7_58
  · exact lpChunk97_7_59
  · exact lpChunk97_7_60
  · exact lpChunk97_7_61
  · exact lpChunk97_7_62
  · exact lpChunk97_7_63
def lpNode97_7 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_7 := .leaf lpCombo97_7
  (lpPass_from_sparse_chunks tenOrbitShape97 (shapeKnown 10 tenOrbitShape97) lpAssume97_7 lpCombo97_7 (fun j => lpChunkClaim97_7[j]!)
    (by decide +kernel) lpAll97_7 (by decide +kernel))

#print axioms lpNode97_7

end UnionClosedBoundary.FiniteMask
