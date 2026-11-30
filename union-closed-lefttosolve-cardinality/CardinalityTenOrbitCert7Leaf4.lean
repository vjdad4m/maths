import CardinalityTenOrbitCert7Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim7_4 : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -12, -2, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -73, -57, -55, -28, 0, 0, 0, 0, -36, -7, -7, 0, -29, -5, -5, -6]
private theorem lpChunk7_4_0 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk7_4_1 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_2 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_3 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_4 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_5 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_6 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_7 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_8 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_9 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk7_4_10 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk7_4_11 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_12 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk7_4_13 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk7_4_14 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk7_4_15 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk7_4_16 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_17 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_18 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_19 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_20 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_21 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_22 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_23 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_24 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_25 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_26 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_27 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_28 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_29 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_30 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_31 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_32 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_33 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_34 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_35 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_36 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_37 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_38 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_39 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_40 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_41 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_42 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_43 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_44 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_45 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_46 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_47 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_48 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 48 = (-73:ℤ) := by decide +kernel
private theorem lpChunk7_4_49 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 49 = (-57:ℤ) := by decide +kernel
private theorem lpChunk7_4_50 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 50 = (-55:ℤ) := by decide +kernel
private theorem lpChunk7_4_51 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 51 = (-28:ℤ) := by decide +kernel
private theorem lpChunk7_4_52 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_53 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_54 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_55 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_56 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 56 = (-36:ℤ) := by decide +kernel
private theorem lpChunk7_4_57 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 57 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_4_58 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 58 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_4_59 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_4_60 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 60 = (-29:ℤ) := by decide +kernel
private theorem lpChunk7_4_61 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk7_4_62 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk7_4_63 : lpSparseChunkValue tenOrbitShape7 lpCombo7_4 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll7_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape7 lpCombo7_4 j.val = lpChunkClaim7_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk7_4_0
  · exact lpChunk7_4_1
  · exact lpChunk7_4_2
  · exact lpChunk7_4_3
  · exact lpChunk7_4_4
  · exact lpChunk7_4_5
  · exact lpChunk7_4_6
  · exact lpChunk7_4_7
  · exact lpChunk7_4_8
  · exact lpChunk7_4_9
  · exact lpChunk7_4_10
  · exact lpChunk7_4_11
  · exact lpChunk7_4_12
  · exact lpChunk7_4_13
  · exact lpChunk7_4_14
  · exact lpChunk7_4_15
  · exact lpChunk7_4_16
  · exact lpChunk7_4_17
  · exact lpChunk7_4_18
  · exact lpChunk7_4_19
  · exact lpChunk7_4_20
  · exact lpChunk7_4_21
  · exact lpChunk7_4_22
  · exact lpChunk7_4_23
  · exact lpChunk7_4_24
  · exact lpChunk7_4_25
  · exact lpChunk7_4_26
  · exact lpChunk7_4_27
  · exact lpChunk7_4_28
  · exact lpChunk7_4_29
  · exact lpChunk7_4_30
  · exact lpChunk7_4_31
  · exact lpChunk7_4_32
  · exact lpChunk7_4_33
  · exact lpChunk7_4_34
  · exact lpChunk7_4_35
  · exact lpChunk7_4_36
  · exact lpChunk7_4_37
  · exact lpChunk7_4_38
  · exact lpChunk7_4_39
  · exact lpChunk7_4_40
  · exact lpChunk7_4_41
  · exact lpChunk7_4_42
  · exact lpChunk7_4_43
  · exact lpChunk7_4_44
  · exact lpChunk7_4_45
  · exact lpChunk7_4_46
  · exact lpChunk7_4_47
  · exact lpChunk7_4_48
  · exact lpChunk7_4_49
  · exact lpChunk7_4_50
  · exact lpChunk7_4_51
  · exact lpChunk7_4_52
  · exact lpChunk7_4_53
  · exact lpChunk7_4_54
  · exact lpChunk7_4_55
  · exact lpChunk7_4_56
  · exact lpChunk7_4_57
  · exact lpChunk7_4_58
  · exact lpChunk7_4_59
  · exact lpChunk7_4_60
  · exact lpChunk7_4_61
  · exact lpChunk7_4_62
  · exact lpChunk7_4_63
def lpNode7_4 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_4 := .leaf lpCombo7_4
  (lpPass_from_sparse_chunks tenOrbitShape7 (shapeKnown 10 tenOrbitShape7) lpAssume7_4 lpCombo7_4 (fun j => lpChunkClaim7_4[j]!)
    (by decide +kernel) lpAll7_4 (by decide +kernel))

#print axioms lpNode7_4

end UnionClosedBoundary.FiniteMask
