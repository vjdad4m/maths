import CardinalityTenOrbitCert125Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim125_7 : List ℤ := [-3, -1, -4, -2, -5, -2, -10, -2, -5, -2, -10, -2, -10, -2, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -21, -10, -23, -3, -22, -3, -7, 0, -23, -3, -7, 0, -7, 0, -5, 0]
private theorem lpChunk125_7_0 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 0 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_7_1 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 1 = (-1:ℤ) := by decide +kernel
private theorem lpChunk125_7_2 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk125_7_3 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_7_4 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 4 = (-5:ℤ) := by decide +kernel
private theorem lpChunk125_7_5 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_7_6 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 6 = (-10:ℤ) := by decide +kernel
private theorem lpChunk125_7_7 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 7 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_7_8 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 8 = (-5:ℤ) := by decide +kernel
private theorem lpChunk125_7_9 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_7_10 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk125_7_11 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 11 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_7_12 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 12 = (-10:ℤ) := by decide +kernel
private theorem lpChunk125_7_13 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_7_14 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 14 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_7_15 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_16 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_17 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_18 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_19 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_20 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_21 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_22 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_23 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_24 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_25 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_26 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_27 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_28 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_29 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_30 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_31 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_32 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_33 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_34 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_35 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_36 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_37 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_38 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_39 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_40 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_41 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_42 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_43 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_44 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_45 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_46 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_47 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_48 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 48 = (-21:ℤ) := by decide +kernel
private theorem lpChunk125_7_49 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 49 = (-10:ℤ) := by decide +kernel
private theorem lpChunk125_7_50 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 50 = (-23:ℤ) := by decide +kernel
private theorem lpChunk125_7_51 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_7_52 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 52 = (-22:ℤ) := by decide +kernel
private theorem lpChunk125_7_53 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_7_54 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 54 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_7_55 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_56 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 56 = (-23:ℤ) := by decide +kernel
private theorem lpChunk125_7_57 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 57 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_7_58 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 58 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_7_59 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_60 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_7_61 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_7_62 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk125_7_63 : lpSparseChunkValue tenOrbitShape125 lpCombo125_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll125_7 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape125 lpCombo125_7 j.val = lpChunkClaim125_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk125_7_0
  · exact lpChunk125_7_1
  · exact lpChunk125_7_2
  · exact lpChunk125_7_3
  · exact lpChunk125_7_4
  · exact lpChunk125_7_5
  · exact lpChunk125_7_6
  · exact lpChunk125_7_7
  · exact lpChunk125_7_8
  · exact lpChunk125_7_9
  · exact lpChunk125_7_10
  · exact lpChunk125_7_11
  · exact lpChunk125_7_12
  · exact lpChunk125_7_13
  · exact lpChunk125_7_14
  · exact lpChunk125_7_15
  · exact lpChunk125_7_16
  · exact lpChunk125_7_17
  · exact lpChunk125_7_18
  · exact lpChunk125_7_19
  · exact lpChunk125_7_20
  · exact lpChunk125_7_21
  · exact lpChunk125_7_22
  · exact lpChunk125_7_23
  · exact lpChunk125_7_24
  · exact lpChunk125_7_25
  · exact lpChunk125_7_26
  · exact lpChunk125_7_27
  · exact lpChunk125_7_28
  · exact lpChunk125_7_29
  · exact lpChunk125_7_30
  · exact lpChunk125_7_31
  · exact lpChunk125_7_32
  · exact lpChunk125_7_33
  · exact lpChunk125_7_34
  · exact lpChunk125_7_35
  · exact lpChunk125_7_36
  · exact lpChunk125_7_37
  · exact lpChunk125_7_38
  · exact lpChunk125_7_39
  · exact lpChunk125_7_40
  · exact lpChunk125_7_41
  · exact lpChunk125_7_42
  · exact lpChunk125_7_43
  · exact lpChunk125_7_44
  · exact lpChunk125_7_45
  · exact lpChunk125_7_46
  · exact lpChunk125_7_47
  · exact lpChunk125_7_48
  · exact lpChunk125_7_49
  · exact lpChunk125_7_50
  · exact lpChunk125_7_51
  · exact lpChunk125_7_52
  · exact lpChunk125_7_53
  · exact lpChunk125_7_54
  · exact lpChunk125_7_55
  · exact lpChunk125_7_56
  · exact lpChunk125_7_57
  · exact lpChunk125_7_58
  · exact lpChunk125_7_59
  · exact lpChunk125_7_60
  · exact lpChunk125_7_61
  · exact lpChunk125_7_62
  · exact lpChunk125_7_63
def lpNode125_7 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_7 := .leaf lpCombo125_7
  (lpPass_from_sparse_chunks tenOrbitShape125 (shapeKnown 10 tenOrbitShape125) lpAssume125_7 lpCombo125_7 (fun j => lpChunkClaim125_7[j]!)
    (by decide +kernel) lpAll125_7 (by decide +kernel))

#print axioms lpNode125_7

end UnionClosedBoundary.FiniteMask
