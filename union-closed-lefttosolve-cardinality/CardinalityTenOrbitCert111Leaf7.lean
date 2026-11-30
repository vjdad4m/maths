import CardinalityTenOrbitCert111Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim111_7 : List ℤ := [-1, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, -46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13, -37, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -49, -66, 0, 0, -23, -4, 0, 0, -13, -9, 0, 0, -5, -8, 0, -17]
private theorem lpChunk111_7_0 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_7_1 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 1 = (-10:ℤ) := by decide +kernel
private theorem lpChunk111_7_2 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_3 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_4 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_5 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_6 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_7 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_8 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_9 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_10 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_11 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_12 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_13 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_14 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_15 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_16 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 16 = (-15:ℤ) := by decide +kernel
private theorem lpChunk111_7_17 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 17 = (-46:ℤ) := by decide +kernel
private theorem lpChunk111_7_18 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_19 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_20 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_21 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_22 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_23 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_24 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_25 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_26 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_27 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_28 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_29 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_30 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_31 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_32 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 32 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_7_33 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 33 = (-37:ℤ) := by decide +kernel
private theorem lpChunk111_7_34 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_35 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_36 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_7_37 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_38 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_39 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_40 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_41 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 41 = (-1:ℤ) := by decide +kernel
private theorem lpChunk111_7_42 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_43 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_44 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_45 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_46 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_47 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_48 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 48 = (-49:ℤ) := by decide +kernel
private theorem lpChunk111_7_49 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 49 = (-66:ℤ) := by decide +kernel
private theorem lpChunk111_7_50 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_51 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_52 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 52 = (-23:ℤ) := by decide +kernel
private theorem lpChunk111_7_53 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk111_7_54 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_55 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_56 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 56 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_7_57 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk111_7_58 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_59 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_60 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk111_7_61 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 61 = (-8:ℤ) := by decide +kernel
private theorem lpChunk111_7_62 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_7_63 : lpSparseChunkValue tenOrbitShape111 lpCombo111_7 63 = (-17:ℤ) := by decide +kernel
private theorem lpAll111_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape111 lpCombo111_7 j.val = lpChunkClaim111_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk111_7_0
  · exact lpChunk111_7_1
  · exact lpChunk111_7_2
  · exact lpChunk111_7_3
  · exact lpChunk111_7_4
  · exact lpChunk111_7_5
  · exact lpChunk111_7_6
  · exact lpChunk111_7_7
  · exact lpChunk111_7_8
  · exact lpChunk111_7_9
  · exact lpChunk111_7_10
  · exact lpChunk111_7_11
  · exact lpChunk111_7_12
  · exact lpChunk111_7_13
  · exact lpChunk111_7_14
  · exact lpChunk111_7_15
  · exact lpChunk111_7_16
  · exact lpChunk111_7_17
  · exact lpChunk111_7_18
  · exact lpChunk111_7_19
  · exact lpChunk111_7_20
  · exact lpChunk111_7_21
  · exact lpChunk111_7_22
  · exact lpChunk111_7_23
  · exact lpChunk111_7_24
  · exact lpChunk111_7_25
  · exact lpChunk111_7_26
  · exact lpChunk111_7_27
  · exact lpChunk111_7_28
  · exact lpChunk111_7_29
  · exact lpChunk111_7_30
  · exact lpChunk111_7_31
  · exact lpChunk111_7_32
  · exact lpChunk111_7_33
  · exact lpChunk111_7_34
  · exact lpChunk111_7_35
  · exact lpChunk111_7_36
  · exact lpChunk111_7_37
  · exact lpChunk111_7_38
  · exact lpChunk111_7_39
  · exact lpChunk111_7_40
  · exact lpChunk111_7_41
  · exact lpChunk111_7_42
  · exact lpChunk111_7_43
  · exact lpChunk111_7_44
  · exact lpChunk111_7_45
  · exact lpChunk111_7_46
  · exact lpChunk111_7_47
  · exact lpChunk111_7_48
  · exact lpChunk111_7_49
  · exact lpChunk111_7_50
  · exact lpChunk111_7_51
  · exact lpChunk111_7_52
  · exact lpChunk111_7_53
  · exact lpChunk111_7_54
  · exact lpChunk111_7_55
  · exact lpChunk111_7_56
  · exact lpChunk111_7_57
  · exact lpChunk111_7_58
  · exact lpChunk111_7_59
  · exact lpChunk111_7_60
  · exact lpChunk111_7_61
  · exact lpChunk111_7_62
  · exact lpChunk111_7_63
def lpNode111_7 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_7 := .leaf lpCombo111_7
  (lpPass_from_sparse_chunks tenOrbitShape111 (shapeKnown 10 tenOrbitShape111) lpAssume111_7 lpCombo111_7 (fun j => lpChunkClaim111_7[j]!)
    (by decide +kernel) lpAll111_7 (by decide +kernel))

#print axioms lpNode111_7

end UnionClosedBoundary.FiniteMask
