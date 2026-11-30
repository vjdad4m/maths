import CardinalityTenOrbitCert97Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim97_8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -48, 0, -30, 0, -30, 0, -17, 0, -33, 0, -20, 0, -14, 0, -14, -15]
private theorem lpChunk97_8_0 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_1 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_2 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_3 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_4 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_5 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_6 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_7 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_8 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_9 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_10 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_11 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_12 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_13 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_14 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_15 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_16 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 16 = (-6:ℤ) := by decide +kernel
private theorem lpChunk97_8_17 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_18 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk97_8_19 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_20 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_21 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_22 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_23 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_24 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_25 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_26 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_27 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_28 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_29 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_30 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_31 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_32 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk97_8_33 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_34 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_35 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_36 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_37 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_38 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_39 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_40 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_41 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_42 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_43 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_44 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_45 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_46 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_47 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_48 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 48 = (-48:ℤ) := by decide +kernel
private theorem lpChunk97_8_49 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_50 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 50 = (-30:ℤ) := by decide +kernel
private theorem lpChunk97_8_51 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_52 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 52 = (-30:ℤ) := by decide +kernel
private theorem lpChunk97_8_53 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_54 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 54 = (-17:ℤ) := by decide +kernel
private theorem lpChunk97_8_55 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_56 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 56 = (-33:ℤ) := by decide +kernel
private theorem lpChunk97_8_57 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_58 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 58 = (-20:ℤ) := by decide +kernel
private theorem lpChunk97_8_59 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_60 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk97_8_61 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_8_62 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk97_8_63 : lpSparseChunkValue tenOrbitShape97 lpCombo97_8 63 = (-15:ℤ) := by decide +kernel
private theorem lpAll97_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape97 lpCombo97_8 j.val = lpChunkClaim97_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk97_8_0
  · exact lpChunk97_8_1
  · exact lpChunk97_8_2
  · exact lpChunk97_8_3
  · exact lpChunk97_8_4
  · exact lpChunk97_8_5
  · exact lpChunk97_8_6
  · exact lpChunk97_8_7
  · exact lpChunk97_8_8
  · exact lpChunk97_8_9
  · exact lpChunk97_8_10
  · exact lpChunk97_8_11
  · exact lpChunk97_8_12
  · exact lpChunk97_8_13
  · exact lpChunk97_8_14
  · exact lpChunk97_8_15
  · exact lpChunk97_8_16
  · exact lpChunk97_8_17
  · exact lpChunk97_8_18
  · exact lpChunk97_8_19
  · exact lpChunk97_8_20
  · exact lpChunk97_8_21
  · exact lpChunk97_8_22
  · exact lpChunk97_8_23
  · exact lpChunk97_8_24
  · exact lpChunk97_8_25
  · exact lpChunk97_8_26
  · exact lpChunk97_8_27
  · exact lpChunk97_8_28
  · exact lpChunk97_8_29
  · exact lpChunk97_8_30
  · exact lpChunk97_8_31
  · exact lpChunk97_8_32
  · exact lpChunk97_8_33
  · exact lpChunk97_8_34
  · exact lpChunk97_8_35
  · exact lpChunk97_8_36
  · exact lpChunk97_8_37
  · exact lpChunk97_8_38
  · exact lpChunk97_8_39
  · exact lpChunk97_8_40
  · exact lpChunk97_8_41
  · exact lpChunk97_8_42
  · exact lpChunk97_8_43
  · exact lpChunk97_8_44
  · exact lpChunk97_8_45
  · exact lpChunk97_8_46
  · exact lpChunk97_8_47
  · exact lpChunk97_8_48
  · exact lpChunk97_8_49
  · exact lpChunk97_8_50
  · exact lpChunk97_8_51
  · exact lpChunk97_8_52
  · exact lpChunk97_8_53
  · exact lpChunk97_8_54
  · exact lpChunk97_8_55
  · exact lpChunk97_8_56
  · exact lpChunk97_8_57
  · exact lpChunk97_8_58
  · exact lpChunk97_8_59
  · exact lpChunk97_8_60
  · exact lpChunk97_8_61
  · exact lpChunk97_8_62
  · exact lpChunk97_8_63
def lpNode97_8 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_8 := .leaf lpCombo97_8
  (lpPass_from_sparse_chunks tenOrbitShape97 (shapeKnown 10 tenOrbitShape97) lpAssume97_8 lpCombo97_8 (fun j => lpChunkClaim97_8[j]!)
    (by decide +kernel) lpAll97_8 (by decide +kernel))

#print axioms lpNode97_8

end UnionClosedBoundary.FiniteMask
