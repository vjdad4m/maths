import CardinalityTenOrbitCert26Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim26_3 : List ℤ := [-28, 0, -32, -37, 0, 0, 0, 0, -63, 0, -31, -11, 0, 0, 0, 0, -12, 0, 0, -3, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, -28, 0, 0, 0, 0, 0, 0, 0, -41, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk26_3_0 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 0 = (-28:ℤ) := by decide +kernel
private theorem lpChunk26_3_1 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_2 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 2 = (-32:ℤ) := by decide +kernel
private theorem lpChunk26_3_3 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 3 = (-37:ℤ) := by decide +kernel
private theorem lpChunk26_3_4 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_5 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_6 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_7 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_8 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 8 = (-63:ℤ) := by decide +kernel
private theorem lpChunk26_3_9 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_10 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 10 = (-31:ℤ) := by decide +kernel
private theorem lpChunk26_3_11 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 11 = (-11:ℤ) := by decide +kernel
private theorem lpChunk26_3_12 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_13 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_14 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_15 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_16 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 16 = (-12:ℤ) := by decide +kernel
private theorem lpChunk26_3_17 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_18 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_19 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 19 = (-3:ℤ) := by decide +kernel
private theorem lpChunk26_3_20 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_21 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_22 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_23 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_24 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 24 = (-18:ℤ) := by decide +kernel
private theorem lpChunk26_3_25 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_26 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_27 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_28 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_29 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_30 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_31 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_32 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 32 = (-28:ℤ) := by decide +kernel
private theorem lpChunk26_3_33 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_34 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_35 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_36 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_37 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_38 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_39 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_40 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 40 = (-41:ℤ) := by decide +kernel
private theorem lpChunk26_3_41 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_42 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_43 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_44 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_45 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_46 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_47 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_48 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk26_3_49 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_50 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_51 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_52 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_53 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_54 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_55 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_56 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk26_3_57 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_58 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_59 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_60 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_61 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_62 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk26_3_63 : lpSparseChunkValue tenOrbitShape26 lpCombo26_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll26_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape26 lpCombo26_3 j.val = lpChunkClaim26_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk26_3_0
  · exact lpChunk26_3_1
  · exact lpChunk26_3_2
  · exact lpChunk26_3_3
  · exact lpChunk26_3_4
  · exact lpChunk26_3_5
  · exact lpChunk26_3_6
  · exact lpChunk26_3_7
  · exact lpChunk26_3_8
  · exact lpChunk26_3_9
  · exact lpChunk26_3_10
  · exact lpChunk26_3_11
  · exact lpChunk26_3_12
  · exact lpChunk26_3_13
  · exact lpChunk26_3_14
  · exact lpChunk26_3_15
  · exact lpChunk26_3_16
  · exact lpChunk26_3_17
  · exact lpChunk26_3_18
  · exact lpChunk26_3_19
  · exact lpChunk26_3_20
  · exact lpChunk26_3_21
  · exact lpChunk26_3_22
  · exact lpChunk26_3_23
  · exact lpChunk26_3_24
  · exact lpChunk26_3_25
  · exact lpChunk26_3_26
  · exact lpChunk26_3_27
  · exact lpChunk26_3_28
  · exact lpChunk26_3_29
  · exact lpChunk26_3_30
  · exact lpChunk26_3_31
  · exact lpChunk26_3_32
  · exact lpChunk26_3_33
  · exact lpChunk26_3_34
  · exact lpChunk26_3_35
  · exact lpChunk26_3_36
  · exact lpChunk26_3_37
  · exact lpChunk26_3_38
  · exact lpChunk26_3_39
  · exact lpChunk26_3_40
  · exact lpChunk26_3_41
  · exact lpChunk26_3_42
  · exact lpChunk26_3_43
  · exact lpChunk26_3_44
  · exact lpChunk26_3_45
  · exact lpChunk26_3_46
  · exact lpChunk26_3_47
  · exact lpChunk26_3_48
  · exact lpChunk26_3_49
  · exact lpChunk26_3_50
  · exact lpChunk26_3_51
  · exact lpChunk26_3_52
  · exact lpChunk26_3_53
  · exact lpChunk26_3_54
  · exact lpChunk26_3_55
  · exact lpChunk26_3_56
  · exact lpChunk26_3_57
  · exact lpChunk26_3_58
  · exact lpChunk26_3_59
  · exact lpChunk26_3_60
  · exact lpChunk26_3_61
  · exact lpChunk26_3_62
  · exact lpChunk26_3_63
def lpNode26_3 : ShapeUnsat 10 tenOrbitShape26 lpAssume26_3 := .leaf lpCombo26_3
  (lpPass_from_sparse_chunks tenOrbitShape26 (shapeKnown 10 tenOrbitShape26) lpAssume26_3 lpCombo26_3 (fun j => lpChunkClaim26_3[j]!)
    (by decide +kernel) lpAll26_3 (by decide +kernel))

#print axioms lpNode26_3

end UnionClosedBoundary.FiniteMask
