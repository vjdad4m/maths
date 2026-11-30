import CardinalityTenOrbitCert202Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim202_5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -8, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, -8, 0, -29, 0, 0, 0, -5, 0, -1, 0, -10, 0, 0, 0, 0, 0, -9, 0, -16, 0, 0, 0, -8, 0, -9, 0, -25, 0, 0, 0, -5, 0, -17, 0, -18, 0, -4, 0, -18, -23]
private theorem lpChunk202_5_0 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_1 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_2 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_3 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_4 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_5 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_6 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_7 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_8 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk202_5_9 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_10 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_5_11 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_12 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_13 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_14 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_15 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_16 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_17 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_18 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 18 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_5_19 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_20 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_21 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_22 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_23 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_24 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 24 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_5_25 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_26 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 26 = (-29:ℤ) := by decide +kernel
private theorem lpChunk202_5_27 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_28 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_29 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_30 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 30 = (-5:ℤ) := by decide +kernel
private theorem lpChunk202_5_31 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_32 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk202_5_33 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_34 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 34 = (-10:ℤ) := by decide +kernel
private theorem lpChunk202_5_35 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_36 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_37 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_38 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_39 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_40 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_5_41 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_42 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 42 = (-16:ℤ) := by decide +kernel
private theorem lpChunk202_5_43 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_44 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_45 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_46 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 46 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_5_47 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_48 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 48 = (-9:ℤ) := by decide +kernel
private theorem lpChunk202_5_49 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_50 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 50 = (-25:ℤ) := by decide +kernel
private theorem lpChunk202_5_51 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_52 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_53 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_54 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk202_5_55 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_56 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 56 = (-17:ℤ) := by decide +kernel
private theorem lpChunk202_5_57 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_58 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 58 = (-18:ℤ) := by decide +kernel
private theorem lpChunk202_5_59 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_60 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk202_5_61 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_5_62 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 62 = (-18:ℤ) := by decide +kernel
private theorem lpChunk202_5_63 : lpSparseChunkValue tenOrbitShape202 lpCombo202_5 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll202_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape202 lpCombo202_5 j.val = lpChunkClaim202_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk202_5_0
  · exact lpChunk202_5_1
  · exact lpChunk202_5_2
  · exact lpChunk202_5_3
  · exact lpChunk202_5_4
  · exact lpChunk202_5_5
  · exact lpChunk202_5_6
  · exact lpChunk202_5_7
  · exact lpChunk202_5_8
  · exact lpChunk202_5_9
  · exact lpChunk202_5_10
  · exact lpChunk202_5_11
  · exact lpChunk202_5_12
  · exact lpChunk202_5_13
  · exact lpChunk202_5_14
  · exact lpChunk202_5_15
  · exact lpChunk202_5_16
  · exact lpChunk202_5_17
  · exact lpChunk202_5_18
  · exact lpChunk202_5_19
  · exact lpChunk202_5_20
  · exact lpChunk202_5_21
  · exact lpChunk202_5_22
  · exact lpChunk202_5_23
  · exact lpChunk202_5_24
  · exact lpChunk202_5_25
  · exact lpChunk202_5_26
  · exact lpChunk202_5_27
  · exact lpChunk202_5_28
  · exact lpChunk202_5_29
  · exact lpChunk202_5_30
  · exact lpChunk202_5_31
  · exact lpChunk202_5_32
  · exact lpChunk202_5_33
  · exact lpChunk202_5_34
  · exact lpChunk202_5_35
  · exact lpChunk202_5_36
  · exact lpChunk202_5_37
  · exact lpChunk202_5_38
  · exact lpChunk202_5_39
  · exact lpChunk202_5_40
  · exact lpChunk202_5_41
  · exact lpChunk202_5_42
  · exact lpChunk202_5_43
  · exact lpChunk202_5_44
  · exact lpChunk202_5_45
  · exact lpChunk202_5_46
  · exact lpChunk202_5_47
  · exact lpChunk202_5_48
  · exact lpChunk202_5_49
  · exact lpChunk202_5_50
  · exact lpChunk202_5_51
  · exact lpChunk202_5_52
  · exact lpChunk202_5_53
  · exact lpChunk202_5_54
  · exact lpChunk202_5_55
  · exact lpChunk202_5_56
  · exact lpChunk202_5_57
  · exact lpChunk202_5_58
  · exact lpChunk202_5_59
  · exact lpChunk202_5_60
  · exact lpChunk202_5_61
  · exact lpChunk202_5_62
  · exact lpChunk202_5_63
def lpNode202_5 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_5 := .leaf lpCombo202_5
  (lpPass_from_sparse_chunks tenOrbitShape202 (shapeKnown 10 tenOrbitShape202) lpAssume202_5 lpCombo202_5 (fun j => lpChunkClaim202_5[j]!)
    (by decide +kernel) lpAll202_5 (by decide +kernel))

#print axioms lpNode202_5

end UnionClosedBoundary.FiniteMask
