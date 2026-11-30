import CardinalityTenOrbitCert111Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim111_4 : List ℤ := [-6, -27, 0, 0, -13, -14, 0, 0, -13, -14, 0, 0, -9, 0, 0, 0, -14, -11, 0, 0, -12, 0, 0, 0, -8, -1, 0, 0, -1, 0, 0, 0, -14, -10, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, -1, 0, 0, 0, -11, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk111_4_0 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_4_1 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 1 = (-27:ℤ) := by decide +kernel
private theorem lpChunk111_4_2 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_3 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_4 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_4_5 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 5 = (-14:ℤ) := by decide +kernel
private theorem lpChunk111_4_6 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_7 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_8 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 8 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_4_9 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 9 = (-14:ℤ) := by decide +kernel
private theorem lpChunk111_4_10 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_11 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_12 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 12 = (-9:ℤ) := by decide +kernel
private theorem lpChunk111_4_13 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_14 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_15 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_16 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 16 = (-14:ℤ) := by decide +kernel
private theorem lpChunk111_4_17 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 17 = (-11:ℤ) := by decide +kernel
private theorem lpChunk111_4_18 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_19 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_20 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 20 = (-12:ℤ) := by decide +kernel
private theorem lpChunk111_4_21 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_22 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_23 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_24 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 24 = (-8:ℤ) := by decide +kernel
private theorem lpChunk111_4_25 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_4_26 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_27 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_28 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_4_29 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_30 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_31 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_32 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 32 = (-14:ℤ) := by decide +kernel
private theorem lpChunk111_4_33 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 33 = (-10:ℤ) := by decide +kernel
private theorem lpChunk111_4_34 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_35 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_36 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk111_4_37 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_38 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_39 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_40 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 40 = (-8:ℤ) := by decide +kernel
private theorem lpChunk111_4_41 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_42 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_43 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_44 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_4_45 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_46 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_47 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_48 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk111_4_49 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_4_50 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_51 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_52 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_4_53 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_54 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_55 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_56 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_4_57 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_58 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_59 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_60 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_61 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_62 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_4_63 : lpSparseChunkValue tenOrbitShape111 lpCombo111_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll111_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape111 lpCombo111_4 j.val = lpChunkClaim111_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk111_4_0
  · exact lpChunk111_4_1
  · exact lpChunk111_4_2
  · exact lpChunk111_4_3
  · exact lpChunk111_4_4
  · exact lpChunk111_4_5
  · exact lpChunk111_4_6
  · exact lpChunk111_4_7
  · exact lpChunk111_4_8
  · exact lpChunk111_4_9
  · exact lpChunk111_4_10
  · exact lpChunk111_4_11
  · exact lpChunk111_4_12
  · exact lpChunk111_4_13
  · exact lpChunk111_4_14
  · exact lpChunk111_4_15
  · exact lpChunk111_4_16
  · exact lpChunk111_4_17
  · exact lpChunk111_4_18
  · exact lpChunk111_4_19
  · exact lpChunk111_4_20
  · exact lpChunk111_4_21
  · exact lpChunk111_4_22
  · exact lpChunk111_4_23
  · exact lpChunk111_4_24
  · exact lpChunk111_4_25
  · exact lpChunk111_4_26
  · exact lpChunk111_4_27
  · exact lpChunk111_4_28
  · exact lpChunk111_4_29
  · exact lpChunk111_4_30
  · exact lpChunk111_4_31
  · exact lpChunk111_4_32
  · exact lpChunk111_4_33
  · exact lpChunk111_4_34
  · exact lpChunk111_4_35
  · exact lpChunk111_4_36
  · exact lpChunk111_4_37
  · exact lpChunk111_4_38
  · exact lpChunk111_4_39
  · exact lpChunk111_4_40
  · exact lpChunk111_4_41
  · exact lpChunk111_4_42
  · exact lpChunk111_4_43
  · exact lpChunk111_4_44
  · exact lpChunk111_4_45
  · exact lpChunk111_4_46
  · exact lpChunk111_4_47
  · exact lpChunk111_4_48
  · exact lpChunk111_4_49
  · exact lpChunk111_4_50
  · exact lpChunk111_4_51
  · exact lpChunk111_4_52
  · exact lpChunk111_4_53
  · exact lpChunk111_4_54
  · exact lpChunk111_4_55
  · exact lpChunk111_4_56
  · exact lpChunk111_4_57
  · exact lpChunk111_4_58
  · exact lpChunk111_4_59
  · exact lpChunk111_4_60
  · exact lpChunk111_4_61
  · exact lpChunk111_4_62
  · exact lpChunk111_4_63
def lpNode111_4 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_4 := .leaf lpCombo111_4
  (lpPass_from_sparse_chunks tenOrbitShape111 (shapeKnown 10 tenOrbitShape111) lpAssume111_4 lpCombo111_4 (fun j => lpChunkClaim111_4[j]!)
    (by decide +kernel) lpAll111_4 (by decide +kernel))

#print axioms lpNode111_4

end UnionClosedBoundary.FiniteMask
