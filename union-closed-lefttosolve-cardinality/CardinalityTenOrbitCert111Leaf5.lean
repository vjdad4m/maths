import CardinalityTenOrbitCert111Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim111_5 : List ℤ := [-2, -5, 0, 0, -15, -15, 0, 0, -16, -22, 0, 0, -37, -40, 0, 0, -2, -1, 0, 0, -9, -6, 0, 0, -9, -6, 0, 0, -31, -1, 0, 0, -2, -1, 0, 0, -11, -6, 0, 0, -9, -6, 0, 0, -22, -1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk111_5_0 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_5_1 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk111_5_2 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_3 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_4 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 4 = (-15:ℤ) := by decide +kernel
private theorem lpChunk111_5_5 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 5 = (-15:ℤ) := by decide +kernel
private theorem lpChunk111_5_6 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_7 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_8 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 8 = (-16:ℤ) := by decide +kernel
private theorem lpChunk111_5_9 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 9 = (-22:ℤ) := by decide +kernel
private theorem lpChunk111_5_10 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_11 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_12 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 12 = (-37:ℤ) := by decide +kernel
private theorem lpChunk111_5_13 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 13 = (-40:ℤ) := by decide +kernel
private theorem lpChunk111_5_14 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_15 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_16 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_5_17 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_5_18 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_19 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_20 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 20 = (-9:ℤ) := by decide +kernel
private theorem lpChunk111_5_21 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_5_22 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_23 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_24 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 24 = (-9:ℤ) := by decide +kernel
private theorem lpChunk111_5_25 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 25 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_5_26 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_27 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_28 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 28 = (-31:ℤ) := by decide +kernel
private theorem lpChunk111_5_29 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 29 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_5_30 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_31 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_32 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 32 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_5_33 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 33 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_5_34 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_35 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_36 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 36 = (-11:ℤ) := by decide +kernel
private theorem lpChunk111_5_37 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 37 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_5_38 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_39 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_40 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk111_5_41 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 41 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_5_42 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_43 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_44 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 44 = (-22:ℤ) := by decide +kernel
private theorem lpChunk111_5_45 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 45 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_5_46 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_47 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_48 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_49 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_50 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_51 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_52 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_5_53 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_54 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_55 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_56 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_5_57 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_58 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_59 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_60 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_61 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_62 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_5_63 : lpSparseChunkValue tenOrbitShape111 lpCombo111_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll111_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape111 lpCombo111_5 j.val = lpChunkClaim111_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk111_5_0
  · exact lpChunk111_5_1
  · exact lpChunk111_5_2
  · exact lpChunk111_5_3
  · exact lpChunk111_5_4
  · exact lpChunk111_5_5
  · exact lpChunk111_5_6
  · exact lpChunk111_5_7
  · exact lpChunk111_5_8
  · exact lpChunk111_5_9
  · exact lpChunk111_5_10
  · exact lpChunk111_5_11
  · exact lpChunk111_5_12
  · exact lpChunk111_5_13
  · exact lpChunk111_5_14
  · exact lpChunk111_5_15
  · exact lpChunk111_5_16
  · exact lpChunk111_5_17
  · exact lpChunk111_5_18
  · exact lpChunk111_5_19
  · exact lpChunk111_5_20
  · exact lpChunk111_5_21
  · exact lpChunk111_5_22
  · exact lpChunk111_5_23
  · exact lpChunk111_5_24
  · exact lpChunk111_5_25
  · exact lpChunk111_5_26
  · exact lpChunk111_5_27
  · exact lpChunk111_5_28
  · exact lpChunk111_5_29
  · exact lpChunk111_5_30
  · exact lpChunk111_5_31
  · exact lpChunk111_5_32
  · exact lpChunk111_5_33
  · exact lpChunk111_5_34
  · exact lpChunk111_5_35
  · exact lpChunk111_5_36
  · exact lpChunk111_5_37
  · exact lpChunk111_5_38
  · exact lpChunk111_5_39
  · exact lpChunk111_5_40
  · exact lpChunk111_5_41
  · exact lpChunk111_5_42
  · exact lpChunk111_5_43
  · exact lpChunk111_5_44
  · exact lpChunk111_5_45
  · exact lpChunk111_5_46
  · exact lpChunk111_5_47
  · exact lpChunk111_5_48
  · exact lpChunk111_5_49
  · exact lpChunk111_5_50
  · exact lpChunk111_5_51
  · exact lpChunk111_5_52
  · exact lpChunk111_5_53
  · exact lpChunk111_5_54
  · exact lpChunk111_5_55
  · exact lpChunk111_5_56
  · exact lpChunk111_5_57
  · exact lpChunk111_5_58
  · exact lpChunk111_5_59
  · exact lpChunk111_5_60
  · exact lpChunk111_5_61
  · exact lpChunk111_5_62
  · exact lpChunk111_5_63
def lpNode111_5 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_5 := .leaf lpCombo111_5
  (lpPass_from_sparse_chunks tenOrbitShape111 (shapeKnown 10 tenOrbitShape111) lpAssume111_5 lpCombo111_5 (fun j => lpChunkClaim111_5[j]!)
    (by decide +kernel) lpAll111_5 (by decide +kernel))

#print axioms lpNode111_5

end UnionClosedBoundary.FiniteMask
