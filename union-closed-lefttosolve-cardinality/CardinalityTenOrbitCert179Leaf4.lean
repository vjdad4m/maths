import CardinalityTenOrbitCert179Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim179_4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, -6, 0, -5, -4, -14, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, -4, 0, -4, -6, -14, 0, 0, 0, -7, 0, -8, -5, -15, 0, -5, -5, -14, -5, -14, -14, -108]
private theorem lpChunk179_4_0 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_1 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_2 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_3 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_4 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_5 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_6 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_7 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_8 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_9 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_10 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_11 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_12 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_13 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_14 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_15 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 15 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_4_16 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_17 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_18 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_19 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_20 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_21 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_22 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_23 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 23 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_4_24 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_25 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_26 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_27 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 27 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_4_28 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_29 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 29 = (-5:ℤ) := by decide +kernel
private theorem lpChunk179_4_30 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_4_31 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 31 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_4_32 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_33 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_34 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_35 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_36 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_37 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_38 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_39 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 39 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_4_40 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_41 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_42 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_43 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_4_44 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_45 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 45 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_4_46 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 46 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_4_47 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 47 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_4_48 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_49 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_50 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_51 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 51 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_4_52 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_53 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 53 = (-8:ℤ) := by decide +kernel
private theorem lpChunk179_4_54 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk179_4_55 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 55 = (-15:ℤ) := by decide +kernel
private theorem lpChunk179_4_56 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_4_57 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 57 = (-5:ℤ) := by decide +kernel
private theorem lpChunk179_4_58 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk179_4_59 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 59 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_4_60 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk179_4_61 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 61 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_4_62 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 62 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_4_63 : lpSparseChunkValue tenOrbitShape179 lpCombo179_4 63 = (-108:ℤ) := by decide +kernel
private theorem lpAll179_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape179 lpCombo179_4 j.val = lpChunkClaim179_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk179_4_0
  · exact lpChunk179_4_1
  · exact lpChunk179_4_2
  · exact lpChunk179_4_3
  · exact lpChunk179_4_4
  · exact lpChunk179_4_5
  · exact lpChunk179_4_6
  · exact lpChunk179_4_7
  · exact lpChunk179_4_8
  · exact lpChunk179_4_9
  · exact lpChunk179_4_10
  · exact lpChunk179_4_11
  · exact lpChunk179_4_12
  · exact lpChunk179_4_13
  · exact lpChunk179_4_14
  · exact lpChunk179_4_15
  · exact lpChunk179_4_16
  · exact lpChunk179_4_17
  · exact lpChunk179_4_18
  · exact lpChunk179_4_19
  · exact lpChunk179_4_20
  · exact lpChunk179_4_21
  · exact lpChunk179_4_22
  · exact lpChunk179_4_23
  · exact lpChunk179_4_24
  · exact lpChunk179_4_25
  · exact lpChunk179_4_26
  · exact lpChunk179_4_27
  · exact lpChunk179_4_28
  · exact lpChunk179_4_29
  · exact lpChunk179_4_30
  · exact lpChunk179_4_31
  · exact lpChunk179_4_32
  · exact lpChunk179_4_33
  · exact lpChunk179_4_34
  · exact lpChunk179_4_35
  · exact lpChunk179_4_36
  · exact lpChunk179_4_37
  · exact lpChunk179_4_38
  · exact lpChunk179_4_39
  · exact lpChunk179_4_40
  · exact lpChunk179_4_41
  · exact lpChunk179_4_42
  · exact lpChunk179_4_43
  · exact lpChunk179_4_44
  · exact lpChunk179_4_45
  · exact lpChunk179_4_46
  · exact lpChunk179_4_47
  · exact lpChunk179_4_48
  · exact lpChunk179_4_49
  · exact lpChunk179_4_50
  · exact lpChunk179_4_51
  · exact lpChunk179_4_52
  · exact lpChunk179_4_53
  · exact lpChunk179_4_54
  · exact lpChunk179_4_55
  · exact lpChunk179_4_56
  · exact lpChunk179_4_57
  · exact lpChunk179_4_58
  · exact lpChunk179_4_59
  · exact lpChunk179_4_60
  · exact lpChunk179_4_61
  · exact lpChunk179_4_62
  · exact lpChunk179_4_63
def lpNode179_4 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_4 := .leaf lpCombo179_4
  (lpPass_from_sparse_chunks tenOrbitShape179 (shapeKnown 10 tenOrbitShape179) lpAssume179_4 lpCombo179_4 (fun j => lpChunkClaim179_4[j]!)
    (by decide +kernel) lpAll179_4 (by decide +kernel))

#print axioms lpNode179_4

end UnionClosedBoundary.FiniteMask
