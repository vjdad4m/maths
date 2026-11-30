import CardinalityTenOrbitCert179Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim179_7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -1, 0, -15, 0, 0, 0, 0, 0, -1, 0, -15, 0, 0, 0, -1, 0, -6, -1, -21, 0, 0, 0, 0, 0, -1, 0, -15, 0, 0, 0, -3, 0, -6, -1, -20, 0, 0, 0, -1, 0, -6, -1, -19, 0, -11, 0, -5, -11, -12, -6, -66]
private theorem lpChunk179_7_0 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_1 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_2 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_3 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_4 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_5 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_6 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_7 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 7 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_7_8 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_9 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_10 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_11 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_12 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_13 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 13 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_14 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_15 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 15 = (-15:ℤ) := by decide +kernel
private theorem lpChunk179_7_16 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_17 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_18 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_19 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_20 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_21 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_22 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_23 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 23 = (-15:ℤ) := by decide +kernel
private theorem lpChunk179_7_24 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_25 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_26 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_27 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_28 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_29 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 29 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_7_30 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 30 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_31 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 31 = (-21:ℤ) := by decide +kernel
private theorem lpChunk179_7_32 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_33 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_34 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_35 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_36 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_37 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 37 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_38 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_39 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 39 = (-15:ℤ) := by decide +kernel
private theorem lpChunk179_7_40 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_41 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_42 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_43 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 43 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_7_44 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_45 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 45 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_7_46 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 46 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_47 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 47 = (-20:ℤ) := by decide +kernel
private theorem lpChunk179_7_48 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_49 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_50 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_51 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_52 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_53 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 53 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_7_54 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_7_55 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 55 = (-19:ℤ) := by decide +kernel
private theorem lpChunk179_7_56 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_57 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 57 = (-11:ℤ) := by decide +kernel
private theorem lpChunk179_7_58 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_7_59 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 59 = (-5:ℤ) := by decide +kernel
private theorem lpChunk179_7_60 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 60 = (-11:ℤ) := by decide +kernel
private theorem lpChunk179_7_61 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 61 = (-12:ℤ) := by decide +kernel
private theorem lpChunk179_7_62 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_7_63 : lpSparseChunkValue tenOrbitShape179 lpCombo179_7 63 = (-66:ℤ) := by decide +kernel
private theorem lpAll179_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape179 lpCombo179_7 j.val = lpChunkClaim179_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk179_7_0
  · exact lpChunk179_7_1
  · exact lpChunk179_7_2
  · exact lpChunk179_7_3
  · exact lpChunk179_7_4
  · exact lpChunk179_7_5
  · exact lpChunk179_7_6
  · exact lpChunk179_7_7
  · exact lpChunk179_7_8
  · exact lpChunk179_7_9
  · exact lpChunk179_7_10
  · exact lpChunk179_7_11
  · exact lpChunk179_7_12
  · exact lpChunk179_7_13
  · exact lpChunk179_7_14
  · exact lpChunk179_7_15
  · exact lpChunk179_7_16
  · exact lpChunk179_7_17
  · exact lpChunk179_7_18
  · exact lpChunk179_7_19
  · exact lpChunk179_7_20
  · exact lpChunk179_7_21
  · exact lpChunk179_7_22
  · exact lpChunk179_7_23
  · exact lpChunk179_7_24
  · exact lpChunk179_7_25
  · exact lpChunk179_7_26
  · exact lpChunk179_7_27
  · exact lpChunk179_7_28
  · exact lpChunk179_7_29
  · exact lpChunk179_7_30
  · exact lpChunk179_7_31
  · exact lpChunk179_7_32
  · exact lpChunk179_7_33
  · exact lpChunk179_7_34
  · exact lpChunk179_7_35
  · exact lpChunk179_7_36
  · exact lpChunk179_7_37
  · exact lpChunk179_7_38
  · exact lpChunk179_7_39
  · exact lpChunk179_7_40
  · exact lpChunk179_7_41
  · exact lpChunk179_7_42
  · exact lpChunk179_7_43
  · exact lpChunk179_7_44
  · exact lpChunk179_7_45
  · exact lpChunk179_7_46
  · exact lpChunk179_7_47
  · exact lpChunk179_7_48
  · exact lpChunk179_7_49
  · exact lpChunk179_7_50
  · exact lpChunk179_7_51
  · exact lpChunk179_7_52
  · exact lpChunk179_7_53
  · exact lpChunk179_7_54
  · exact lpChunk179_7_55
  · exact lpChunk179_7_56
  · exact lpChunk179_7_57
  · exact lpChunk179_7_58
  · exact lpChunk179_7_59
  · exact lpChunk179_7_60
  · exact lpChunk179_7_61
  · exact lpChunk179_7_62
  · exact lpChunk179_7_63
def lpNode179_7 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_7 := .leaf lpCombo179_7
  (lpPass_from_sparse_chunks tenOrbitShape179 (shapeKnown 10 tenOrbitShape179) lpAssume179_7 lpCombo179_7 (fun j => lpChunkClaim179_7[j]!)
    (by decide +kernel) lpAll179_7 (by decide +kernel))

#print axioms lpNode179_7

end UnionClosedBoundary.FiniteMask
