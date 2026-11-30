import CardinalityTenOrbitCert179Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim179_5 : List ℤ := [-8, -25, -25, -29, -13, -9, -9, -30, -14, -10, -9, -29, -6, -2, -2, -1, -13, -9, -9, -30, -6, -2, -2, -1, -6, -2, -2, -1, 0, 0, 0, 0, -13, -9, -9, -30, -6, -2, -2, -1, -6, -2, -2, -1, 0, 0, 0, 0, -6, -2, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk179_5_0 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk179_5_1 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 1 = (-25:ℤ) := by decide +kernel
private theorem lpChunk179_5_2 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 2 = (-25:ℤ) := by decide +kernel
private theorem lpChunk179_5_3 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 3 = (-29:ℤ) := by decide +kernel
private theorem lpChunk179_5_4 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_5_5 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 5 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_6 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_7 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 7 = (-30:ℤ) := by decide +kernel
private theorem lpChunk179_5_8 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 8 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_5_9 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 9 = (-10:ℤ) := by decide +kernel
private theorem lpChunk179_5_10 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 10 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_11 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 11 = (-29:ℤ) := by decide +kernel
private theorem lpChunk179_5_12 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_5_13 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_14 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_15 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_5_16 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 16 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_5_17 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 17 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_18 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_19 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 19 = (-30:ℤ) := by decide +kernel
private theorem lpChunk179_5_20 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_5_21 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_22 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_23 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_5_24 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_5_25 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_26 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_27 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_5_28 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_29 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_30 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_31 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_32 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 32 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_5_33 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 33 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_34 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 34 = (-9:ℤ) := by decide +kernel
private theorem lpChunk179_5_35 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 35 = (-30:ℤ) := by decide +kernel
private theorem lpChunk179_5_36 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 36 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_5_37 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 37 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_38 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_39 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_5_40 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_5_41 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_42 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_43 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_5_44 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_45 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_46 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_47 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_48 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 48 = (-6:ℤ) := by decide +kernel
private theorem lpChunk179_5_49 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_50 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 50 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_5_51 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk179_5_52 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_53 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_54 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_55 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_56 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_57 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_58 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_59 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_60 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_61 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_62 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_5_63 : lpSparseChunkValue tenOrbitShape179 lpCombo179_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll179_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape179 lpCombo179_5 j.val = lpChunkClaim179_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk179_5_0
  · exact lpChunk179_5_1
  · exact lpChunk179_5_2
  · exact lpChunk179_5_3
  · exact lpChunk179_5_4
  · exact lpChunk179_5_5
  · exact lpChunk179_5_6
  · exact lpChunk179_5_7
  · exact lpChunk179_5_8
  · exact lpChunk179_5_9
  · exact lpChunk179_5_10
  · exact lpChunk179_5_11
  · exact lpChunk179_5_12
  · exact lpChunk179_5_13
  · exact lpChunk179_5_14
  · exact lpChunk179_5_15
  · exact lpChunk179_5_16
  · exact lpChunk179_5_17
  · exact lpChunk179_5_18
  · exact lpChunk179_5_19
  · exact lpChunk179_5_20
  · exact lpChunk179_5_21
  · exact lpChunk179_5_22
  · exact lpChunk179_5_23
  · exact lpChunk179_5_24
  · exact lpChunk179_5_25
  · exact lpChunk179_5_26
  · exact lpChunk179_5_27
  · exact lpChunk179_5_28
  · exact lpChunk179_5_29
  · exact lpChunk179_5_30
  · exact lpChunk179_5_31
  · exact lpChunk179_5_32
  · exact lpChunk179_5_33
  · exact lpChunk179_5_34
  · exact lpChunk179_5_35
  · exact lpChunk179_5_36
  · exact lpChunk179_5_37
  · exact lpChunk179_5_38
  · exact lpChunk179_5_39
  · exact lpChunk179_5_40
  · exact lpChunk179_5_41
  · exact lpChunk179_5_42
  · exact lpChunk179_5_43
  · exact lpChunk179_5_44
  · exact lpChunk179_5_45
  · exact lpChunk179_5_46
  · exact lpChunk179_5_47
  · exact lpChunk179_5_48
  · exact lpChunk179_5_49
  · exact lpChunk179_5_50
  · exact lpChunk179_5_51
  · exact lpChunk179_5_52
  · exact lpChunk179_5_53
  · exact lpChunk179_5_54
  · exact lpChunk179_5_55
  · exact lpChunk179_5_56
  · exact lpChunk179_5_57
  · exact lpChunk179_5_58
  · exact lpChunk179_5_59
  · exact lpChunk179_5_60
  · exact lpChunk179_5_61
  · exact lpChunk179_5_62
  · exact lpChunk179_5_63
def lpNode179_5 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_5 := .leaf lpCombo179_5
  (lpPass_from_sparse_chunks tenOrbitShape179 (shapeKnown 10 tenOrbitShape179) lpAssume179_5 lpCombo179_5 (fun j => lpChunkClaim179_5[j]!)
    (by decide +kernel) lpAll179_5 (by decide +kernel))

#print axioms lpNode179_5

end UnionClosedBoundary.FiniteMask
