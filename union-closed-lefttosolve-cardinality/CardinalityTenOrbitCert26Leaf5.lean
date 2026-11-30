import CardinalityTenOrbitCert26Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim26_5 : List ℤ := [-5, 0, -4, -17, 0, 0, 0, 0, -51, 0, -32, -47, 0, 0, 0, 0, -7, 0, -3, -7, 0, 0, 0, 0, -60, 0, -18, -23, 0, 0, 0, 0, -4, 0, -3, -6, 0, 0, 0, 0, -62, 0, -18, -21, 0, 0, 0, 0, -3, 0, -1, -1, 0, 0, 0, 0, -40, 0, -5, -12, -32, 0, -6, -7]
private theorem lpChunk26_5_0 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk26_5_1 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_2 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk26_5_3 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk26_5_4 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_5 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_6 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_7 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_8 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 8 = (-51:ℤ) := by decide +kernel
private theorem lpChunk26_5_9 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_10 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 10 = (-32:ℤ) := by decide +kernel
private theorem lpChunk26_5_11 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 11 = (-47:ℤ) := by decide +kernel
private theorem lpChunk26_5_12 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_13 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_14 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_15 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_16 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk26_5_17 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_18 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk26_5_19 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 19 = (-7:ℤ) := by decide +kernel
private theorem lpChunk26_5_20 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_21 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_22 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_23 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_24 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 24 = (-60:ℤ) := by decide +kernel
private theorem lpChunk26_5_25 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_26 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 26 = (-18:ℤ) := by decide +kernel
private theorem lpChunk26_5_27 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 27 = (-23:ℤ) := by decide +kernel
private theorem lpChunk26_5_28 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_29 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_30 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_31 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_32 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 32 = (-4:ℤ) := by decide +kernel
private theorem lpChunk26_5_33 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_34 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk26_5_35 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 35 = (-6:ℤ) := by decide +kernel
private theorem lpChunk26_5_36 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_37 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_38 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_39 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_40 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 40 = (-62:ℤ) := by decide +kernel
private theorem lpChunk26_5_41 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_42 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 42 = (-18:ℤ) := by decide +kernel
private theorem lpChunk26_5_43 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 43 = (-21:ℤ) := by decide +kernel
private theorem lpChunk26_5_44 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_45 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_46 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_47 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_48 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk26_5_49 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_50 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk26_5_51 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk26_5_52 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_53 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_54 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_55 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_56 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 56 = (-40:ℤ) := by decide +kernel
private theorem lpChunk26_5_57 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_58 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk26_5_59 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 59 = (-12:ℤ) := by decide +kernel
private theorem lpChunk26_5_60 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 60 = (-32:ℤ) := by decide +kernel
private theorem lpChunk26_5_61 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_5_62 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk26_5_63 : lpSparseChunkValue tenOrbitShape26 lpCombo26_5 63 = (-7:ℤ) := by decide +kernel
private theorem lpAll26_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape26 lpCombo26_5 j.val = lpChunkClaim26_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk26_5_0
  · exact lpChunk26_5_1
  · exact lpChunk26_5_2
  · exact lpChunk26_5_3
  · exact lpChunk26_5_4
  · exact lpChunk26_5_5
  · exact lpChunk26_5_6
  · exact lpChunk26_5_7
  · exact lpChunk26_5_8
  · exact lpChunk26_5_9
  · exact lpChunk26_5_10
  · exact lpChunk26_5_11
  · exact lpChunk26_5_12
  · exact lpChunk26_5_13
  · exact lpChunk26_5_14
  · exact lpChunk26_5_15
  · exact lpChunk26_5_16
  · exact lpChunk26_5_17
  · exact lpChunk26_5_18
  · exact lpChunk26_5_19
  · exact lpChunk26_5_20
  · exact lpChunk26_5_21
  · exact lpChunk26_5_22
  · exact lpChunk26_5_23
  · exact lpChunk26_5_24
  · exact lpChunk26_5_25
  · exact lpChunk26_5_26
  · exact lpChunk26_5_27
  · exact lpChunk26_5_28
  · exact lpChunk26_5_29
  · exact lpChunk26_5_30
  · exact lpChunk26_5_31
  · exact lpChunk26_5_32
  · exact lpChunk26_5_33
  · exact lpChunk26_5_34
  · exact lpChunk26_5_35
  · exact lpChunk26_5_36
  · exact lpChunk26_5_37
  · exact lpChunk26_5_38
  · exact lpChunk26_5_39
  · exact lpChunk26_5_40
  · exact lpChunk26_5_41
  · exact lpChunk26_5_42
  · exact lpChunk26_5_43
  · exact lpChunk26_5_44
  · exact lpChunk26_5_45
  · exact lpChunk26_5_46
  · exact lpChunk26_5_47
  · exact lpChunk26_5_48
  · exact lpChunk26_5_49
  · exact lpChunk26_5_50
  · exact lpChunk26_5_51
  · exact lpChunk26_5_52
  · exact lpChunk26_5_53
  · exact lpChunk26_5_54
  · exact lpChunk26_5_55
  · exact lpChunk26_5_56
  · exact lpChunk26_5_57
  · exact lpChunk26_5_58
  · exact lpChunk26_5_59
  · exact lpChunk26_5_60
  · exact lpChunk26_5_61
  · exact lpChunk26_5_62
  · exact lpChunk26_5_63
def lpNode26_5 : ShapeUnsat 10 tenOrbitShape26 lpAssume26_5 := .leaf lpCombo26_5
  (lpPass_from_sparse_chunks tenOrbitShape26 (shapeKnown 10 tenOrbitShape26) lpAssume26_5 lpCombo26_5 (fun j => lpChunkClaim26_5[j]!)
    (by decide +kernel) lpAll26_5 (by decide +kernel))

#print axioms lpNode26_5

end UnionClosedBoundary.FiniteMask
