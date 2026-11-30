import CardinalityTenOrbitCert111Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim111_6 : List ℤ := [-5, -37, 0, 0, -24, -50, 0, 0, -7, -21, 0, 0, -17, -13, 0, 0, -7, -22, 0, 0, -17, -13, 0, 0, -3, -6, 0, 0, -5, -2, 0, 0, -8, -23, 0, 0, -17, -13, 0, 0, -4, -6, 0, 0, -4, -2, 0, 0, -4, -6, 0, 0, -3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk111_6_0 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk111_6_1 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 1 = (-37:ℤ) := by decide +kernel
private theorem lpChunk111_6_2 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_3 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_4 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 4 = (-24:ℤ) := by decide +kernel
private theorem lpChunk111_6_5 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 5 = (-50:ℤ) := by decide +kernel
private theorem lpChunk111_6_6 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_7 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_8 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk111_6_9 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 9 = (-21:ℤ) := by decide +kernel
private theorem lpChunk111_6_10 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_11 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_12 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 12 = (-17:ℤ) := by decide +kernel
private theorem lpChunk111_6_13 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 13 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_6_14 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_15 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_16 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk111_6_17 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 17 = (-22:ℤ) := by decide +kernel
private theorem lpChunk111_6_18 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_19 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_20 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 20 = (-17:ℤ) := by decide +kernel
private theorem lpChunk111_6_21 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 21 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_6_22 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_23 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_24 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk111_6_25 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 25 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_6_26 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_27 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_28 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk111_6_29 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_6_30 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_31 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_32 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 32 = (-8:ℤ) := by decide +kernel
private theorem lpChunk111_6_33 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 33 = (-23:ℤ) := by decide +kernel
private theorem lpChunk111_6_34 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_35 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_36 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 36 = (-17:ℤ) := by decide +kernel
private theorem lpChunk111_6_37 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk111_6_38 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_39 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_40 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk111_6_41 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 41 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_6_42 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_43 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_44 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 44 = (-4:ℤ) := by decide +kernel
private theorem lpChunk111_6_45 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_6_46 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_47 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_48 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk111_6_49 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 49 = (-6:ℤ) := by decide +kernel
private theorem lpChunk111_6_50 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_51 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_52 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 52 = (-3:ℤ) := by decide +kernel
private theorem lpChunk111_6_53 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk111_6_54 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_55 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_56 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_57 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_58 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_59 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_60 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_61 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_62 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk111_6_63 : lpSparseChunkValue tenOrbitShape111 lpCombo111_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll111_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape111 lpCombo111_6 j.val = lpChunkClaim111_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk111_6_0
  · exact lpChunk111_6_1
  · exact lpChunk111_6_2
  · exact lpChunk111_6_3
  · exact lpChunk111_6_4
  · exact lpChunk111_6_5
  · exact lpChunk111_6_6
  · exact lpChunk111_6_7
  · exact lpChunk111_6_8
  · exact lpChunk111_6_9
  · exact lpChunk111_6_10
  · exact lpChunk111_6_11
  · exact lpChunk111_6_12
  · exact lpChunk111_6_13
  · exact lpChunk111_6_14
  · exact lpChunk111_6_15
  · exact lpChunk111_6_16
  · exact lpChunk111_6_17
  · exact lpChunk111_6_18
  · exact lpChunk111_6_19
  · exact lpChunk111_6_20
  · exact lpChunk111_6_21
  · exact lpChunk111_6_22
  · exact lpChunk111_6_23
  · exact lpChunk111_6_24
  · exact lpChunk111_6_25
  · exact lpChunk111_6_26
  · exact lpChunk111_6_27
  · exact lpChunk111_6_28
  · exact lpChunk111_6_29
  · exact lpChunk111_6_30
  · exact lpChunk111_6_31
  · exact lpChunk111_6_32
  · exact lpChunk111_6_33
  · exact lpChunk111_6_34
  · exact lpChunk111_6_35
  · exact lpChunk111_6_36
  · exact lpChunk111_6_37
  · exact lpChunk111_6_38
  · exact lpChunk111_6_39
  · exact lpChunk111_6_40
  · exact lpChunk111_6_41
  · exact lpChunk111_6_42
  · exact lpChunk111_6_43
  · exact lpChunk111_6_44
  · exact lpChunk111_6_45
  · exact lpChunk111_6_46
  · exact lpChunk111_6_47
  · exact lpChunk111_6_48
  · exact lpChunk111_6_49
  · exact lpChunk111_6_50
  · exact lpChunk111_6_51
  · exact lpChunk111_6_52
  · exact lpChunk111_6_53
  · exact lpChunk111_6_54
  · exact lpChunk111_6_55
  · exact lpChunk111_6_56
  · exact lpChunk111_6_57
  · exact lpChunk111_6_58
  · exact lpChunk111_6_59
  · exact lpChunk111_6_60
  · exact lpChunk111_6_61
  · exact lpChunk111_6_62
  · exact lpChunk111_6_63
def lpNode111_6 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_6 := .leaf lpCombo111_6
  (lpPass_from_sparse_chunks tenOrbitShape111 (shapeKnown 10 tenOrbitShape111) lpAssume111_6 lpCombo111_6 (fun j => lpChunkClaim111_6[j]!)
    (by decide +kernel) lpAll111_6 (by decide +kernel))

#print axioms lpNode111_6

end UnionClosedBoundary.FiniteMask
