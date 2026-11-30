import CardinalityTenOrbitCert202Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim202_7 : List ℤ := [-11, 0, -7, 0, -7, 0, 0, 0, -7, 0, 0, 0, 0, 0, -2, 0, -28, 0, -9, 0, -14, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -27, 0, -14, 0, -9, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, -53, 0, -8, 0, -11, 0, 0, 0, -8, 0, 0, 0, 0, 0, -3, -9]
private theorem lpChunk202_7_0 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 0 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_7_1 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_2 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 2 = (-7:ℤ) := by decide +kernel
private theorem lpChunk202_7_3 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_4 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 4 = (-7:ℤ) := by decide +kernel
private theorem lpChunk202_7_5 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_6 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_7 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_8 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk202_7_9 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_10 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_11 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_12 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_13 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_14 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk202_7_15 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_16 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 16 = (-28:ℤ) := by decide +kernel
private theorem lpChunk202_7_17 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_18 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 18 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_7_19 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_20 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk202_7_21 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_22 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_23 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_24 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 24 = (-12:ℤ) := by decide +kernel
private theorem lpChunk202_7_25 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_26 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_27 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_28 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_29 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_30 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_31 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_32 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 32 = (-27:ℤ) := by decide +kernel
private theorem lpChunk202_7_33 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_34 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 34 = (-14:ℤ) := by decide +kernel
private theorem lpChunk202_7_35 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_36 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_7_37 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_38 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_39 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_40 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_7_41 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_42 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_43 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_44 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_45 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_46 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_47 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_48 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 48 = (-53:ℤ) := by decide +kernel
private theorem lpChunk202_7_49 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_50 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_7_51 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_52 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 52 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_7_53 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_54 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_55 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_56 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 56 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_7_57 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_58 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_59 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_60 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_61 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_7_62 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk202_7_63 : lpSparseChunkValue tenOrbitShape202 lpCombo202_7 63 = (-9:ℤ) := by decide +kernel
private theorem lpAll202_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape202 lpCombo202_7 j.val = lpChunkClaim202_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk202_7_0
  · exact lpChunk202_7_1
  · exact lpChunk202_7_2
  · exact lpChunk202_7_3
  · exact lpChunk202_7_4
  · exact lpChunk202_7_5
  · exact lpChunk202_7_6
  · exact lpChunk202_7_7
  · exact lpChunk202_7_8
  · exact lpChunk202_7_9
  · exact lpChunk202_7_10
  · exact lpChunk202_7_11
  · exact lpChunk202_7_12
  · exact lpChunk202_7_13
  · exact lpChunk202_7_14
  · exact lpChunk202_7_15
  · exact lpChunk202_7_16
  · exact lpChunk202_7_17
  · exact lpChunk202_7_18
  · exact lpChunk202_7_19
  · exact lpChunk202_7_20
  · exact lpChunk202_7_21
  · exact lpChunk202_7_22
  · exact lpChunk202_7_23
  · exact lpChunk202_7_24
  · exact lpChunk202_7_25
  · exact lpChunk202_7_26
  · exact lpChunk202_7_27
  · exact lpChunk202_7_28
  · exact lpChunk202_7_29
  · exact lpChunk202_7_30
  · exact lpChunk202_7_31
  · exact lpChunk202_7_32
  · exact lpChunk202_7_33
  · exact lpChunk202_7_34
  · exact lpChunk202_7_35
  · exact lpChunk202_7_36
  · exact lpChunk202_7_37
  · exact lpChunk202_7_38
  · exact lpChunk202_7_39
  · exact lpChunk202_7_40
  · exact lpChunk202_7_41
  · exact lpChunk202_7_42
  · exact lpChunk202_7_43
  · exact lpChunk202_7_44
  · exact lpChunk202_7_45
  · exact lpChunk202_7_46
  · exact lpChunk202_7_47
  · exact lpChunk202_7_48
  · exact lpChunk202_7_49
  · exact lpChunk202_7_50
  · exact lpChunk202_7_51
  · exact lpChunk202_7_52
  · exact lpChunk202_7_53
  · exact lpChunk202_7_54
  · exact lpChunk202_7_55
  · exact lpChunk202_7_56
  · exact lpChunk202_7_57
  · exact lpChunk202_7_58
  · exact lpChunk202_7_59
  · exact lpChunk202_7_60
  · exact lpChunk202_7_61
  · exact lpChunk202_7_62
  · exact lpChunk202_7_63
def lpNode202_7 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_7 := .leaf lpCombo202_7
  (lpPass_from_sparse_chunks tenOrbitShape202 (shapeKnown 10 tenOrbitShape202) lpAssume202_7 lpCombo202_7 (fun j => lpChunkClaim202_7[j]!)
    (by decide +kernel) lpAll202_7 (by decide +kernel))

#print axioms lpNode202_7

end UnionClosedBoundary.FiniteMask
