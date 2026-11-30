import CardinalityTenOrbitCert7Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim7_7 : List ℤ := [-3, -13, -13, -37, 0, 0, 0, 0, -2, -7, -7, -5, -2, -8, -8, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -29, -71, -72, -131, 0, 0, 0, 0, -14, -9, -9, -30, -8, -18, -18, -104]
private theorem lpChunk7_7_0 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk7_7_1 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 1 = (-13:ℤ) := by decide +kernel
private theorem lpChunk7_7_2 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 2 = (-13:ℤ) := by decide +kernel
private theorem lpChunk7_7_3 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 3 = (-37:ℤ) := by decide +kernel
private theorem lpChunk7_7_4 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_5 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_6 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_7 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_8 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk7_7_9 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_7_10 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 10 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_7_11 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 11 = (-5:ℤ) := by decide +kernel
private theorem lpChunk7_7_12 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk7_7_13 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 13 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_7_14 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_7_15 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 15 = (-6:ℤ) := by decide +kernel
private theorem lpChunk7_7_16 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_17 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_18 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_19 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_20 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_21 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_22 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_23 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_24 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_25 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_26 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_27 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_28 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_29 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_30 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_31 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_32 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_33 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_34 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_35 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_36 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_37 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_38 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_39 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_40 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_41 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_42 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_43 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_44 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_45 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_46 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_47 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_48 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 48 = (-29:ℤ) := by decide +kernel
private theorem lpChunk7_7_49 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 49 = (-71:ℤ) := by decide +kernel
private theorem lpChunk7_7_50 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 50 = (-72:ℤ) := by decide +kernel
private theorem lpChunk7_7_51 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 51 = (-131:ℤ) := by decide +kernel
private theorem lpChunk7_7_52 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_53 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_54 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_55 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_7_56 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 56 = (-14:ℤ) := by decide +kernel
private theorem lpChunk7_7_57 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk7_7_58 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 58 = (-9:ℤ) := by decide +kernel
private theorem lpChunk7_7_59 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 59 = (-30:ℤ) := by decide +kernel
private theorem lpChunk7_7_60 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_7_61 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 61 = (-18:ℤ) := by decide +kernel
private theorem lpChunk7_7_62 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 62 = (-18:ℤ) := by decide +kernel
private theorem lpChunk7_7_63 : lpSparseChunkValue tenOrbitShape7 lpCombo7_7 63 = (-104:ℤ) := by decide +kernel
private theorem lpAll7_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape7 lpCombo7_7 j.val = lpChunkClaim7_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk7_7_0
  · exact lpChunk7_7_1
  · exact lpChunk7_7_2
  · exact lpChunk7_7_3
  · exact lpChunk7_7_4
  · exact lpChunk7_7_5
  · exact lpChunk7_7_6
  · exact lpChunk7_7_7
  · exact lpChunk7_7_8
  · exact lpChunk7_7_9
  · exact lpChunk7_7_10
  · exact lpChunk7_7_11
  · exact lpChunk7_7_12
  · exact lpChunk7_7_13
  · exact lpChunk7_7_14
  · exact lpChunk7_7_15
  · exact lpChunk7_7_16
  · exact lpChunk7_7_17
  · exact lpChunk7_7_18
  · exact lpChunk7_7_19
  · exact lpChunk7_7_20
  · exact lpChunk7_7_21
  · exact lpChunk7_7_22
  · exact lpChunk7_7_23
  · exact lpChunk7_7_24
  · exact lpChunk7_7_25
  · exact lpChunk7_7_26
  · exact lpChunk7_7_27
  · exact lpChunk7_7_28
  · exact lpChunk7_7_29
  · exact lpChunk7_7_30
  · exact lpChunk7_7_31
  · exact lpChunk7_7_32
  · exact lpChunk7_7_33
  · exact lpChunk7_7_34
  · exact lpChunk7_7_35
  · exact lpChunk7_7_36
  · exact lpChunk7_7_37
  · exact lpChunk7_7_38
  · exact lpChunk7_7_39
  · exact lpChunk7_7_40
  · exact lpChunk7_7_41
  · exact lpChunk7_7_42
  · exact lpChunk7_7_43
  · exact lpChunk7_7_44
  · exact lpChunk7_7_45
  · exact lpChunk7_7_46
  · exact lpChunk7_7_47
  · exact lpChunk7_7_48
  · exact lpChunk7_7_49
  · exact lpChunk7_7_50
  · exact lpChunk7_7_51
  · exact lpChunk7_7_52
  · exact lpChunk7_7_53
  · exact lpChunk7_7_54
  · exact lpChunk7_7_55
  · exact lpChunk7_7_56
  · exact lpChunk7_7_57
  · exact lpChunk7_7_58
  · exact lpChunk7_7_59
  · exact lpChunk7_7_60
  · exact lpChunk7_7_61
  · exact lpChunk7_7_62
  · exact lpChunk7_7_63
def lpNode7_7 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_7 := .leaf lpCombo7_7
  (lpPass_from_sparse_chunks tenOrbitShape7 (shapeKnown 10 tenOrbitShape7) lpAssume7_7 lpCombo7_7 (fun j => lpChunkClaim7_7[j]!)
    (by decide +kernel) lpAll7_7 (by decide +kernel))

#print axioms lpNode7_7

end UnionClosedBoundary.FiniteMask
