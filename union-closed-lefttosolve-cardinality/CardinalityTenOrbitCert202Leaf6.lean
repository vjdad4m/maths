import CardinalityTenOrbitCert202Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim202_6 : List ℤ := [-10, 0, -11, 0, -11, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, -22, 0, -11, 0, -14, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, -22, 0, -14, 0, -11, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -36, 0, -15, 0, -10, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk202_6_0 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 0 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_6_1 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_2 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 2 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_6_3 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_4 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 4 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_6_5 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_6 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_7 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_8 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 8 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_6_9 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_10 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_11 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_12 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_13 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_14 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_15 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_16 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 16 = (-22:ℤ) := by decide +kernel
private theorem lpChunk202_6_17 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_18 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 18 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_6_19 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_20 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk202_6_21 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_22 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_23 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_24 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 24 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_6_25 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_26 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_27 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_28 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_29 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_30 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_31 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_32 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 32 = (-22:ℤ) := by decide +kernel
private theorem lpChunk202_6_33 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_34 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 34 = (-14:ℤ) := by decide +kernel
private theorem lpChunk202_6_35 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_36 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 36 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_6_37 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_38 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_39 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_40 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 40 = (-12:ℤ) := by decide +kernel
private theorem lpChunk202_6_41 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_42 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_43 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_44 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_45 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_46 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_47 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_48 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 48 = (-36:ℤ) := by decide +kernel
private theorem lpChunk202_6_49 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_50 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 50 = (-15:ℤ) := by decide +kernel
private theorem lpChunk202_6_51 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_52 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 52 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_6_53 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_54 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_55 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_56 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 56 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_6_57 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_58 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_59 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_60 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_61 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_62 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_6_63 : lpSparseChunkValue tenOrbitShape202 lpCombo202_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll202_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape202 lpCombo202_6 j.val = lpChunkClaim202_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk202_6_0
  · exact lpChunk202_6_1
  · exact lpChunk202_6_2
  · exact lpChunk202_6_3
  · exact lpChunk202_6_4
  · exact lpChunk202_6_5
  · exact lpChunk202_6_6
  · exact lpChunk202_6_7
  · exact lpChunk202_6_8
  · exact lpChunk202_6_9
  · exact lpChunk202_6_10
  · exact lpChunk202_6_11
  · exact lpChunk202_6_12
  · exact lpChunk202_6_13
  · exact lpChunk202_6_14
  · exact lpChunk202_6_15
  · exact lpChunk202_6_16
  · exact lpChunk202_6_17
  · exact lpChunk202_6_18
  · exact lpChunk202_6_19
  · exact lpChunk202_6_20
  · exact lpChunk202_6_21
  · exact lpChunk202_6_22
  · exact lpChunk202_6_23
  · exact lpChunk202_6_24
  · exact lpChunk202_6_25
  · exact lpChunk202_6_26
  · exact lpChunk202_6_27
  · exact lpChunk202_6_28
  · exact lpChunk202_6_29
  · exact lpChunk202_6_30
  · exact lpChunk202_6_31
  · exact lpChunk202_6_32
  · exact lpChunk202_6_33
  · exact lpChunk202_6_34
  · exact lpChunk202_6_35
  · exact lpChunk202_6_36
  · exact lpChunk202_6_37
  · exact lpChunk202_6_38
  · exact lpChunk202_6_39
  · exact lpChunk202_6_40
  · exact lpChunk202_6_41
  · exact lpChunk202_6_42
  · exact lpChunk202_6_43
  · exact lpChunk202_6_44
  · exact lpChunk202_6_45
  · exact lpChunk202_6_46
  · exact lpChunk202_6_47
  · exact lpChunk202_6_48
  · exact lpChunk202_6_49
  · exact lpChunk202_6_50
  · exact lpChunk202_6_51
  · exact lpChunk202_6_52
  · exact lpChunk202_6_53
  · exact lpChunk202_6_54
  · exact lpChunk202_6_55
  · exact lpChunk202_6_56
  · exact lpChunk202_6_57
  · exact lpChunk202_6_58
  · exact lpChunk202_6_59
  · exact lpChunk202_6_60
  · exact lpChunk202_6_61
  · exact lpChunk202_6_62
  · exact lpChunk202_6_63
def lpNode202_6 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_6 := .leaf lpCombo202_6
  (lpPass_from_sparse_chunks tenOrbitShape202 (shapeKnown 10 tenOrbitShape202) lpAssume202_6 lpCombo202_6 (fun j => lpChunkClaim202_6[j]!)
    (by decide +kernel) lpAll202_6 (by decide +kernel))

#print axioms lpNode202_6

end UnionClosedBoundary.FiniteMask
