import CardinalityTenOrbitCert26Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim26_4 : List ℤ := [-12, 0, -8, -17, 0, 0, 0, 0, -27, 0, -6, -8, 0, 0, 0, 0, -26, 0, -6, -9, 0, 0, 0, 0, -29, 0, -1, -1, 0, 0, 0, 0, -17, 0, -4, -4, 0, 0, 0, 0, -21, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0, -1, 0, 0, 0, 0, -9, 0, 0, 0, -11, 0, 0, 0]
private theorem lpChunk26_4_0 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 0 = (-12:ℤ) := by decide +kernel
private theorem lpChunk26_4_1 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_2 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk26_4_3 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 3 = (-17:ℤ) := by decide +kernel
private theorem lpChunk26_4_4 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_5 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_6 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_7 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_8 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 8 = (-27:ℤ) := by decide +kernel
private theorem lpChunk26_4_9 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_10 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk26_4_11 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 11 = (-8:ℤ) := by decide +kernel
private theorem lpChunk26_4_12 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_13 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_14 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_15 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_16 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 16 = (-26:ℤ) := by decide +kernel
private theorem lpChunk26_4_17 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_18 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 18 = (-6:ℤ) := by decide +kernel
private theorem lpChunk26_4_19 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 19 = (-9:ℤ) := by decide +kernel
private theorem lpChunk26_4_20 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_21 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_22 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_23 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_24 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 24 = (-29:ℤ) := by decide +kernel
private theorem lpChunk26_4_25 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_26 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk26_4_27 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk26_4_28 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_29 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_30 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_31 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_32 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 32 = (-17:ℤ) := by decide +kernel
private theorem lpChunk26_4_33 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_34 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 34 = (-4:ℤ) := by decide +kernel
private theorem lpChunk26_4_35 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 35 = (-4:ℤ) := by decide +kernel
private theorem lpChunk26_4_36 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_37 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_38 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_39 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_40 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 40 = (-21:ℤ) := by decide +kernel
private theorem lpChunk26_4_41 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_42 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_43 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_44 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_45 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_46 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_47 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_48 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 48 = (-17:ℤ) := by decide +kernel
private theorem lpChunk26_4_49 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_50 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_51 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk26_4_52 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_53 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_54 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_55 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_56 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 56 = (-9:ℤ) := by decide +kernel
private theorem lpChunk26_4_57 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_58 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_59 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_60 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 60 = (-11:ℤ) := by decide +kernel
private theorem lpChunk26_4_61 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_62 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_4_63 : lpSparseChunkValue tenOrbitShape26 lpCombo26_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll26_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape26 lpCombo26_4 j.val = lpChunkClaim26_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk26_4_0
  · exact lpChunk26_4_1
  · exact lpChunk26_4_2
  · exact lpChunk26_4_3
  · exact lpChunk26_4_4
  · exact lpChunk26_4_5
  · exact lpChunk26_4_6
  · exact lpChunk26_4_7
  · exact lpChunk26_4_8
  · exact lpChunk26_4_9
  · exact lpChunk26_4_10
  · exact lpChunk26_4_11
  · exact lpChunk26_4_12
  · exact lpChunk26_4_13
  · exact lpChunk26_4_14
  · exact lpChunk26_4_15
  · exact lpChunk26_4_16
  · exact lpChunk26_4_17
  · exact lpChunk26_4_18
  · exact lpChunk26_4_19
  · exact lpChunk26_4_20
  · exact lpChunk26_4_21
  · exact lpChunk26_4_22
  · exact lpChunk26_4_23
  · exact lpChunk26_4_24
  · exact lpChunk26_4_25
  · exact lpChunk26_4_26
  · exact lpChunk26_4_27
  · exact lpChunk26_4_28
  · exact lpChunk26_4_29
  · exact lpChunk26_4_30
  · exact lpChunk26_4_31
  · exact lpChunk26_4_32
  · exact lpChunk26_4_33
  · exact lpChunk26_4_34
  · exact lpChunk26_4_35
  · exact lpChunk26_4_36
  · exact lpChunk26_4_37
  · exact lpChunk26_4_38
  · exact lpChunk26_4_39
  · exact lpChunk26_4_40
  · exact lpChunk26_4_41
  · exact lpChunk26_4_42
  · exact lpChunk26_4_43
  · exact lpChunk26_4_44
  · exact lpChunk26_4_45
  · exact lpChunk26_4_46
  · exact lpChunk26_4_47
  · exact lpChunk26_4_48
  · exact lpChunk26_4_49
  · exact lpChunk26_4_50
  · exact lpChunk26_4_51
  · exact lpChunk26_4_52
  · exact lpChunk26_4_53
  · exact lpChunk26_4_54
  · exact lpChunk26_4_55
  · exact lpChunk26_4_56
  · exact lpChunk26_4_57
  · exact lpChunk26_4_58
  · exact lpChunk26_4_59
  · exact lpChunk26_4_60
  · exact lpChunk26_4_61
  · exact lpChunk26_4_62
  · exact lpChunk26_4_63
def lpNode26_4 : ShapeUnsat 10 tenOrbitShape26 lpAssume26_4 := .leaf lpCombo26_4
  (lpPass_from_sparse_chunks tenOrbitShape26 (shapeKnown 10 tenOrbitShape26) lpAssume26_4 lpCombo26_4 (fun j => lpChunkClaim26_4[j]!)
    (by decide +kernel) lpAll26_4 (by decide +kernel))

#print axioms lpNode26_4

end UnionClosedBoundary.FiniteMask
