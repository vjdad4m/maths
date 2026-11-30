import CardinalityTenOrbitCert16Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim16_3 : List ℤ := [-15, -56, 0, 0, -4, -16, 0, 0, -4, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -74, -161, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, -16, -7, -45]
private theorem lpChunk16_3_0 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 0 = (-15:ℤ) := by decide +kernel
private theorem lpChunk16_3_1 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 1 = (-56:ℤ) := by decide +kernel
private theorem lpChunk16_3_2 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_3 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_4 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk16_3_5 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 5 = (-16:ℤ) := by decide +kernel
private theorem lpChunk16_3_6 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_7 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_8 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk16_3_9 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 9 = (-16:ℤ) := by decide +kernel
private theorem lpChunk16_3_10 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_11 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_12 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_13 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_14 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_15 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_16 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_17 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_18 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_19 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_20 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_21 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_22 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_23 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_24 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_25 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_26 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_27 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_28 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_29 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_30 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_31 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_32 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_33 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_34 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_35 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_36 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_37 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_38 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_39 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_40 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_41 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_42 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_43 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_44 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_45 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_46 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_47 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_48 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 48 = (-74:ℤ) := by decide +kernel
private theorem lpChunk16_3_49 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 49 = (-161:ℤ) := by decide +kernel
private theorem lpChunk16_3_50 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_51 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_52 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_53 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_54 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_55 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_56 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk16_3_57 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_58 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_59 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_60 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk16_3_61 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 61 = (-16:ℤ) := by decide +kernel
private theorem lpChunk16_3_62 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 62 = (-7:ℤ) := by decide +kernel
private theorem lpChunk16_3_63 : lpSparseChunkValue tenOrbitShape16 lpCombo16_3 63 = (-45:ℤ) := by decide +kernel
private theorem lpAll16_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape16 lpCombo16_3 j.val = lpChunkClaim16_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk16_3_0
  · exact lpChunk16_3_1
  · exact lpChunk16_3_2
  · exact lpChunk16_3_3
  · exact lpChunk16_3_4
  · exact lpChunk16_3_5
  · exact lpChunk16_3_6
  · exact lpChunk16_3_7
  · exact lpChunk16_3_8
  · exact lpChunk16_3_9
  · exact lpChunk16_3_10
  · exact lpChunk16_3_11
  · exact lpChunk16_3_12
  · exact lpChunk16_3_13
  · exact lpChunk16_3_14
  · exact lpChunk16_3_15
  · exact lpChunk16_3_16
  · exact lpChunk16_3_17
  · exact lpChunk16_3_18
  · exact lpChunk16_3_19
  · exact lpChunk16_3_20
  · exact lpChunk16_3_21
  · exact lpChunk16_3_22
  · exact lpChunk16_3_23
  · exact lpChunk16_3_24
  · exact lpChunk16_3_25
  · exact lpChunk16_3_26
  · exact lpChunk16_3_27
  · exact lpChunk16_3_28
  · exact lpChunk16_3_29
  · exact lpChunk16_3_30
  · exact lpChunk16_3_31
  · exact lpChunk16_3_32
  · exact lpChunk16_3_33
  · exact lpChunk16_3_34
  · exact lpChunk16_3_35
  · exact lpChunk16_3_36
  · exact lpChunk16_3_37
  · exact lpChunk16_3_38
  · exact lpChunk16_3_39
  · exact lpChunk16_3_40
  · exact lpChunk16_3_41
  · exact lpChunk16_3_42
  · exact lpChunk16_3_43
  · exact lpChunk16_3_44
  · exact lpChunk16_3_45
  · exact lpChunk16_3_46
  · exact lpChunk16_3_47
  · exact lpChunk16_3_48
  · exact lpChunk16_3_49
  · exact lpChunk16_3_50
  · exact lpChunk16_3_51
  · exact lpChunk16_3_52
  · exact lpChunk16_3_53
  · exact lpChunk16_3_54
  · exact lpChunk16_3_55
  · exact lpChunk16_3_56
  · exact lpChunk16_3_57
  · exact lpChunk16_3_58
  · exact lpChunk16_3_59
  · exact lpChunk16_3_60
  · exact lpChunk16_3_61
  · exact lpChunk16_3_62
  · exact lpChunk16_3_63
def lpNode16_3 : ShapeUnsat 10 tenOrbitShape16 lpAssume16_3 := .leaf lpCombo16_3
  (lpPass_from_sparse_chunks tenOrbitShape16 (shapeKnown 10 tenOrbitShape16) lpAssume16_3 lpCombo16_3 (fun j => lpChunkClaim16_3[j]!)
    (by decide +kernel) lpAll16_3 (by decide +kernel))

#print axioms lpNode16_3

end UnionClosedBoundary.FiniteMask
