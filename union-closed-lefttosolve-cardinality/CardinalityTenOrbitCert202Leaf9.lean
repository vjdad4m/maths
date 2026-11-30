import CardinalityTenOrbitCert202Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim202_9 : List ℤ := [-15, 0, -29, 0, -28, 0, -61, 0, -6, 0, -8, 0, -8, 0, -39, 0, -7, 0, -8, 0, -8, 0, -39, 0, 0, 0, 0, 0, 0, 0, -13, 0, -7, 0, -8, 0, -8, 0, -39, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, -4]
private theorem lpChunk202_9_0 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 0 = (-15:ℤ) := by decide +kernel
private theorem lpChunk202_9_1 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_2 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 2 = (-29:ℤ) := by decide +kernel
private theorem lpChunk202_9_3 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_4 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 4 = (-28:ℤ) := by decide +kernel
private theorem lpChunk202_9_5 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_6 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 6 = (-61:ℤ) := by decide +kernel
private theorem lpChunk202_9_7 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_8 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 8 = (-6:ℤ) := by decide +kernel
private theorem lpChunk202_9_9 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_10 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_9_11 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_12 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_9_13 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_14 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 14 = (-39:ℤ) := by decide +kernel
private theorem lpChunk202_9_15 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_16 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk202_9_17 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_18 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 18 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_9_19 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_20 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_9_21 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_22 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 22 = (-39:ℤ) := by decide +kernel
private theorem lpChunk202_9_23 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_24 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_25 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_26 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_27 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_28 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_29 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_30 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 30 = (-13:ℤ) := by decide +kernel
private theorem lpChunk202_9_31 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_32 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 32 = (-7:ℤ) := by decide +kernel
private theorem lpChunk202_9_33 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_34 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_9_35 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_36 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk202_9_37 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_38 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 38 = (-39:ℤ) := by decide +kernel
private theorem lpChunk202_9_39 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_40 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_41 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_42 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_43 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_44 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_45 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_46 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk202_9_47 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_48 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_49 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_50 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_51 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_52 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_53 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_54 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 54 = (-12:ℤ) := by decide +kernel
private theorem lpChunk202_9_55 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_56 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_57 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_58 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_59 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_60 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_61 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_62 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk202_9_63 : lpSparseChunkValue tenOrbitShape202 lpCombo202_9 63 = (-4:ℤ) := by decide +kernel
private theorem lpAll202_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape202 lpCombo202_9 j.val = lpChunkClaim202_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk202_9_0
  · exact lpChunk202_9_1
  · exact lpChunk202_9_2
  · exact lpChunk202_9_3
  · exact lpChunk202_9_4
  · exact lpChunk202_9_5
  · exact lpChunk202_9_6
  · exact lpChunk202_9_7
  · exact lpChunk202_9_8
  · exact lpChunk202_9_9
  · exact lpChunk202_9_10
  · exact lpChunk202_9_11
  · exact lpChunk202_9_12
  · exact lpChunk202_9_13
  · exact lpChunk202_9_14
  · exact lpChunk202_9_15
  · exact lpChunk202_9_16
  · exact lpChunk202_9_17
  · exact lpChunk202_9_18
  · exact lpChunk202_9_19
  · exact lpChunk202_9_20
  · exact lpChunk202_9_21
  · exact lpChunk202_9_22
  · exact lpChunk202_9_23
  · exact lpChunk202_9_24
  · exact lpChunk202_9_25
  · exact lpChunk202_9_26
  · exact lpChunk202_9_27
  · exact lpChunk202_9_28
  · exact lpChunk202_9_29
  · exact lpChunk202_9_30
  · exact lpChunk202_9_31
  · exact lpChunk202_9_32
  · exact lpChunk202_9_33
  · exact lpChunk202_9_34
  · exact lpChunk202_9_35
  · exact lpChunk202_9_36
  · exact lpChunk202_9_37
  · exact lpChunk202_9_38
  · exact lpChunk202_9_39
  · exact lpChunk202_9_40
  · exact lpChunk202_9_41
  · exact lpChunk202_9_42
  · exact lpChunk202_9_43
  · exact lpChunk202_9_44
  · exact lpChunk202_9_45
  · exact lpChunk202_9_46
  · exact lpChunk202_9_47
  · exact lpChunk202_9_48
  · exact lpChunk202_9_49
  · exact lpChunk202_9_50
  · exact lpChunk202_9_51
  · exact lpChunk202_9_52
  · exact lpChunk202_9_53
  · exact lpChunk202_9_54
  · exact lpChunk202_9_55
  · exact lpChunk202_9_56
  · exact lpChunk202_9_57
  · exact lpChunk202_9_58
  · exact lpChunk202_9_59
  · exact lpChunk202_9_60
  · exact lpChunk202_9_61
  · exact lpChunk202_9_62
  · exact lpChunk202_9_63
def lpNode202_9 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_9 := .leaf lpCombo202_9
  (lpPass_from_sparse_chunks tenOrbitShape202 (shapeKnown 10 tenOrbitShape202) lpAssume202_9 lpCombo202_9 (fun j => lpChunkClaim202_9[j]!)
    (by decide +kernel) lpAll202_9 (by decide +kernel))

#print axioms lpNode202_9

end UnionClosedBoundary.FiniteMask
