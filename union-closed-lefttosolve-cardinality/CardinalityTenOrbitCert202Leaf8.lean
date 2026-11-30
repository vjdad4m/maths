import CardinalityTenOrbitCert202Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim202_8 : List ℤ := [-11, 0, -4, 0, -4, 0, 0, 0, -22, 0, -8, 0, -8, 0, 0, 0, -21, 0, -8, 0, -8, 0, 0, 0, -24, 0, -9, 0, -9, 0, 0, 0, -21, 0, -8, 0, -9, 0, 0, 0, -24, 0, -10, 0, -9, 0, 0, 0, -24, 0, -10, 0, -9, 0, 0, 0, -28, 0, -5, 0, -5, 0, 0, 0]
private theorem lpChunk202_8_0 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 0 = (-11:ℤ) := by decide +kernel
private theorem lpChunk202_8_1 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_2 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk202_8_3 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_4 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk202_8_5 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_6 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_7 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_8 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 8 = (-22:ℤ) := by decide +kernel
private theorem lpChunk202_8_9 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_10 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_8_11 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_12 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_8_13 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_14 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_15 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_16 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 16 = (-21:ℤ) := by decide +kernel
private theorem lpChunk202_8_17 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_18 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 18 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_8_19 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_20 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_8_21 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_22 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_23 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_24 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 24 = (-24:ℤ) := by decide +kernel
private theorem lpChunk202_8_25 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_26 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 26 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_8_27 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_28 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 28 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_8_29 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_30 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_31 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_32 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 32 = (-21:ℤ) := by decide +kernel
private theorem lpChunk202_8_33 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_34 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_8_35 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_36 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_8_37 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_38 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_39 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_40 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 40 = (-24:ℤ) := by decide +kernel
private theorem lpChunk202_8_41 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_42 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 42 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_8_43 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_44 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 44 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_8_45 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_46 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_47 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_48 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 48 = (-24:ℤ) := by decide +kernel
private theorem lpChunk202_8_49 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_50 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 50 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_8_51 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_52 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 52 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_8_53 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_54 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_55 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_56 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 56 = (-28:ℤ) := by decide +kernel
private theorem lpChunk202_8_57 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_58 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk202_8_59 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_60 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk202_8_61 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_62 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_8_63 : lpSparseChunkValue tenOrbitShape202 lpCombo202_8 63 = (0:ℤ) := by decide +kernel
private theorem lpAll202_8 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape202 lpCombo202_8 j.val = lpChunkClaim202_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk202_8_0
  · exact lpChunk202_8_1
  · exact lpChunk202_8_2
  · exact lpChunk202_8_3
  · exact lpChunk202_8_4
  · exact lpChunk202_8_5
  · exact lpChunk202_8_6
  · exact lpChunk202_8_7
  · exact lpChunk202_8_8
  · exact lpChunk202_8_9
  · exact lpChunk202_8_10
  · exact lpChunk202_8_11
  · exact lpChunk202_8_12
  · exact lpChunk202_8_13
  · exact lpChunk202_8_14
  · exact lpChunk202_8_15
  · exact lpChunk202_8_16
  · exact lpChunk202_8_17
  · exact lpChunk202_8_18
  · exact lpChunk202_8_19
  · exact lpChunk202_8_20
  · exact lpChunk202_8_21
  · exact lpChunk202_8_22
  · exact lpChunk202_8_23
  · exact lpChunk202_8_24
  · exact lpChunk202_8_25
  · exact lpChunk202_8_26
  · exact lpChunk202_8_27
  · exact lpChunk202_8_28
  · exact lpChunk202_8_29
  · exact lpChunk202_8_30
  · exact lpChunk202_8_31
  · exact lpChunk202_8_32
  · exact lpChunk202_8_33
  · exact lpChunk202_8_34
  · exact lpChunk202_8_35
  · exact lpChunk202_8_36
  · exact lpChunk202_8_37
  · exact lpChunk202_8_38
  · exact lpChunk202_8_39
  · exact lpChunk202_8_40
  · exact lpChunk202_8_41
  · exact lpChunk202_8_42
  · exact lpChunk202_8_43
  · exact lpChunk202_8_44
  · exact lpChunk202_8_45
  · exact lpChunk202_8_46
  · exact lpChunk202_8_47
  · exact lpChunk202_8_48
  · exact lpChunk202_8_49
  · exact lpChunk202_8_50
  · exact lpChunk202_8_51
  · exact lpChunk202_8_52
  · exact lpChunk202_8_53
  · exact lpChunk202_8_54
  · exact lpChunk202_8_55
  · exact lpChunk202_8_56
  · exact lpChunk202_8_57
  · exact lpChunk202_8_58
  · exact lpChunk202_8_59
  · exact lpChunk202_8_60
  · exact lpChunk202_8_61
  · exact lpChunk202_8_62
  · exact lpChunk202_8_63
def lpNode202_8 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_8 := .leaf lpCombo202_8
  (lpPass_from_sparse_chunks tenOrbitShape202 (shapeKnown 10 tenOrbitShape202) lpAssume202_8 lpCombo202_8 (fun j => lpChunkClaim202_8[j]!)
    (by decide +kernel) lpAll202_8 (by decide +kernel))

#print axioms lpNode202_8

end UnionClosedBoundary.FiniteMask
