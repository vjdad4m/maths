import CardinalityTenOrbitCert179Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim179_6 : List ℤ := [-4, -13, -13, -7, -13, -8, -8, -24, -7, -3, -2, -2, -3, -2, -2, -14, -7, -3, -2, -2, -2, -2, -2, -14, -4, -3, 0, 0, 0, 0, 0, 0, -7, -3, -3, -2, -3, -2, -2, -13, -4, 0, -3, 0, 0, 0, 0, 0, -4, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4]
private theorem lpChunk179_6_0 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_6_1 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 1 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_6_2 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 2 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_6_3 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 3 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_6_4 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_6_5 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 5 = (-8:ℤ) := by decide +kernel
private theorem lpChunk179_6_6 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 6 = (-8:ℤ) := by decide +kernel
private theorem lpChunk179_6_7 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 7 = (-24:ℤ) := by decide +kernel
private theorem lpChunk179_6_8 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_6_9 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_10 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_11 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_12 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_13 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_14 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_15 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 15 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_6_16 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_6_17 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_18 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 18 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_19 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 19 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_20 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_21 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_22 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_23 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 23 = (-14:ℤ) := by decide +kernel
private theorem lpChunk179_6_24 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_6_25 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_26 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_27 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_28 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_29 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_30 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_31 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_32 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 32 = (-7:ℤ) := by decide +kernel
private theorem lpChunk179_6_33 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_34 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_35 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_36 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 36 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_37 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 37 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_38 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk179_6_39 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 39 = (-13:ℤ) := by decide +kernel
private theorem lpChunk179_6_40 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_6_41 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_42 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_43 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_44 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_45 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_46 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_47 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_48 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk179_6_49 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk179_6_50 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_51 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_52 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_53 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_54 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_55 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_56 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_57 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_58 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_59 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_60 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_61 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_62 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk179_6_63 : lpSparseChunkValue tenOrbitShape179 lpCombo179_6 63 = (-4:ℤ) := by decide +kernel
private theorem lpAll179_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape179 lpCombo179_6 j.val = lpChunkClaim179_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk179_6_0
  · exact lpChunk179_6_1
  · exact lpChunk179_6_2
  · exact lpChunk179_6_3
  · exact lpChunk179_6_4
  · exact lpChunk179_6_5
  · exact lpChunk179_6_6
  · exact lpChunk179_6_7
  · exact lpChunk179_6_8
  · exact lpChunk179_6_9
  · exact lpChunk179_6_10
  · exact lpChunk179_6_11
  · exact lpChunk179_6_12
  · exact lpChunk179_6_13
  · exact lpChunk179_6_14
  · exact lpChunk179_6_15
  · exact lpChunk179_6_16
  · exact lpChunk179_6_17
  · exact lpChunk179_6_18
  · exact lpChunk179_6_19
  · exact lpChunk179_6_20
  · exact lpChunk179_6_21
  · exact lpChunk179_6_22
  · exact lpChunk179_6_23
  · exact lpChunk179_6_24
  · exact lpChunk179_6_25
  · exact lpChunk179_6_26
  · exact lpChunk179_6_27
  · exact lpChunk179_6_28
  · exact lpChunk179_6_29
  · exact lpChunk179_6_30
  · exact lpChunk179_6_31
  · exact lpChunk179_6_32
  · exact lpChunk179_6_33
  · exact lpChunk179_6_34
  · exact lpChunk179_6_35
  · exact lpChunk179_6_36
  · exact lpChunk179_6_37
  · exact lpChunk179_6_38
  · exact lpChunk179_6_39
  · exact lpChunk179_6_40
  · exact lpChunk179_6_41
  · exact lpChunk179_6_42
  · exact lpChunk179_6_43
  · exact lpChunk179_6_44
  · exact lpChunk179_6_45
  · exact lpChunk179_6_46
  · exact lpChunk179_6_47
  · exact lpChunk179_6_48
  · exact lpChunk179_6_49
  · exact lpChunk179_6_50
  · exact lpChunk179_6_51
  · exact lpChunk179_6_52
  · exact lpChunk179_6_53
  · exact lpChunk179_6_54
  · exact lpChunk179_6_55
  · exact lpChunk179_6_56
  · exact lpChunk179_6_57
  · exact lpChunk179_6_58
  · exact lpChunk179_6_59
  · exact lpChunk179_6_60
  · exact lpChunk179_6_61
  · exact lpChunk179_6_62
  · exact lpChunk179_6_63
def lpNode179_6 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_6 := .leaf lpCombo179_6
  (lpPass_from_sparse_chunks tenOrbitShape179 (shapeKnown 10 tenOrbitShape179) lpAssume179_6 lpCombo179_6 (fun j => lpChunkClaim179_6[j]!)
    (by decide +kernel) lpAll179_6 (by decide +kernel))

#print axioms lpNode179_6

end UnionClosedBoundary.FiniteMask
