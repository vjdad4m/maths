import CardinalityTenOrbitCert66Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim66_5 : List ℤ := [-1, 0, 0, -5, -1, -4, -2, -2, -1, -2, -4, -2, -8, -7, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, -14, -14, 0, -29, -19, -18, 0, -29, -18, -19, 0, -33, -23, -22, 0]
private theorem lpChunk66_5_0 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_5_1 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_2 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_3 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 3 = (-5:ℤ) := by decide +kernel
private theorem lpChunk66_5_4 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_5_5 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 5 = (-4:ℤ) := by decide +kernel
private theorem lpChunk66_5_6 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_5_7 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 7 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_5_8 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk66_5_9 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_5_10 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 10 = (-4:ℤ) := by decide +kernel
private theorem lpChunk66_5_11 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk66_5_12 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk66_5_13 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 13 = (-7:ℤ) := by decide +kernel
private theorem lpChunk66_5_14 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk66_5_15 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_16 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_17 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_18 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_19 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_20 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_21 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_22 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_23 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_24 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_25 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_26 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_27 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_28 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_29 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_30 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_31 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_32 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_33 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_34 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_35 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_36 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_37 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_38 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_39 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_40 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_41 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_42 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_43 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_44 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_45 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_46 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_47 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_48 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 48 = (-16:ℤ) := by decide +kernel
private theorem lpChunk66_5_49 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 49 = (-14:ℤ) := by decide +kernel
private theorem lpChunk66_5_50 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk66_5_51 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_52 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 52 = (-29:ℤ) := by decide +kernel
private theorem lpChunk66_5_53 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 53 = (-19:ℤ) := by decide +kernel
private theorem lpChunk66_5_54 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 54 = (-18:ℤ) := by decide +kernel
private theorem lpChunk66_5_55 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_56 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 56 = (-29:ℤ) := by decide +kernel
private theorem lpChunk66_5_57 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 57 = (-18:ℤ) := by decide +kernel
private theorem lpChunk66_5_58 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 58 = (-19:ℤ) := by decide +kernel
private theorem lpChunk66_5_59 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk66_5_60 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 60 = (-33:ℤ) := by decide +kernel
private theorem lpChunk66_5_61 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 61 = (-23:ℤ) := by decide +kernel
private theorem lpChunk66_5_62 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 62 = (-22:ℤ) := by decide +kernel
private theorem lpChunk66_5_63 : lpSparseChunkValue tenOrbitShape66 lpCombo66_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll66_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape66 lpCombo66_5 j.val = lpChunkClaim66_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk66_5_0
  · exact lpChunk66_5_1
  · exact lpChunk66_5_2
  · exact lpChunk66_5_3
  · exact lpChunk66_5_4
  · exact lpChunk66_5_5
  · exact lpChunk66_5_6
  · exact lpChunk66_5_7
  · exact lpChunk66_5_8
  · exact lpChunk66_5_9
  · exact lpChunk66_5_10
  · exact lpChunk66_5_11
  · exact lpChunk66_5_12
  · exact lpChunk66_5_13
  · exact lpChunk66_5_14
  · exact lpChunk66_5_15
  · exact lpChunk66_5_16
  · exact lpChunk66_5_17
  · exact lpChunk66_5_18
  · exact lpChunk66_5_19
  · exact lpChunk66_5_20
  · exact lpChunk66_5_21
  · exact lpChunk66_5_22
  · exact lpChunk66_5_23
  · exact lpChunk66_5_24
  · exact lpChunk66_5_25
  · exact lpChunk66_5_26
  · exact lpChunk66_5_27
  · exact lpChunk66_5_28
  · exact lpChunk66_5_29
  · exact lpChunk66_5_30
  · exact lpChunk66_5_31
  · exact lpChunk66_5_32
  · exact lpChunk66_5_33
  · exact lpChunk66_5_34
  · exact lpChunk66_5_35
  · exact lpChunk66_5_36
  · exact lpChunk66_5_37
  · exact lpChunk66_5_38
  · exact lpChunk66_5_39
  · exact lpChunk66_5_40
  · exact lpChunk66_5_41
  · exact lpChunk66_5_42
  · exact lpChunk66_5_43
  · exact lpChunk66_5_44
  · exact lpChunk66_5_45
  · exact lpChunk66_5_46
  · exact lpChunk66_5_47
  · exact lpChunk66_5_48
  · exact lpChunk66_5_49
  · exact lpChunk66_5_50
  · exact lpChunk66_5_51
  · exact lpChunk66_5_52
  · exact lpChunk66_5_53
  · exact lpChunk66_5_54
  · exact lpChunk66_5_55
  · exact lpChunk66_5_56
  · exact lpChunk66_5_57
  · exact lpChunk66_5_58
  · exact lpChunk66_5_59
  · exact lpChunk66_5_60
  · exact lpChunk66_5_61
  · exact lpChunk66_5_62
  · exact lpChunk66_5_63
def lpNode66_5 : ShapeUnsat 10 tenOrbitShape66 lpAssume66_5 := .leaf lpCombo66_5
  (lpPass_from_sparse_chunks tenOrbitShape66 (shapeKnown 10 tenOrbitShape66) lpAssume66_5 lpCombo66_5 (fun j => lpChunkClaim66_5[j]!)
    (by decide +kernel) lpAll66_5 (by decide +kernel))

#print axioms lpNode66_5

end UnionClosedBoundary.FiniteMask
