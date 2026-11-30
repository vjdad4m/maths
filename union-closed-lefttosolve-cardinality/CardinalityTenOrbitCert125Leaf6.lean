import CardinalityTenOrbitCert125Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim125_6 : List ℤ := [-1, -2, -2, 0, -9, -6, -6, -1, -6, -5, -3, 0, -20, -9, -9, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, -3, -4, 0, -20, -8, -7, 0, -15, -4, -4, 0, -26, -9, -9, 0]
private theorem lpChunk125_6_0 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk125_6_1 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_6_2 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_6_3 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_4 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_6_5 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_6_6 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_6_7 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 7 = (-1:ℤ) := by decide +kernel
private theorem lpChunk125_6_8 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 8 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_6_9 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 9 = (-5:ℤ) := by decide +kernel
private theorem lpChunk125_6_10 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_6_11 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_12 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 12 = (-20:ℤ) := by decide +kernel
private theorem lpChunk125_6_13 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 13 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_6_14 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 14 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_6_15 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk125_6_16 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_17 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_18 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_19 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_20 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_21 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_22 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_23 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_24 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_25 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_26 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_27 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_28 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_29 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_30 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_31 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_32 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_33 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_34 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_35 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_36 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_37 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_38 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_39 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_40 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_41 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_42 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_43 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_44 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_45 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_46 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_47 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_48 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk125_6_49 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk125_6_50 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk125_6_51 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_52 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 52 = (-20:ℤ) := by decide +kernel
private theorem lpChunk125_6_53 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 53 = (-8:ℤ) := by decide +kernel
private theorem lpChunk125_6_54 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 54 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_6_55 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_56 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 56 = (-15:ℤ) := by decide +kernel
private theorem lpChunk125_6_57 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk125_6_58 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 58 = (-4:ℤ) := by decide +kernel
private theorem lpChunk125_6_59 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_6_60 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 60 = (-26:ℤ) := by decide +kernel
private theorem lpChunk125_6_61 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_6_62 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 62 = (-9:ℤ) := by decide +kernel
private theorem lpChunk125_6_63 : lpSparseChunkValue tenOrbitShape125 lpCombo125_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll125_6 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape125 lpCombo125_6 j.val = lpChunkClaim125_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk125_6_0
  · exact lpChunk125_6_1
  · exact lpChunk125_6_2
  · exact lpChunk125_6_3
  · exact lpChunk125_6_4
  · exact lpChunk125_6_5
  · exact lpChunk125_6_6
  · exact lpChunk125_6_7
  · exact lpChunk125_6_8
  · exact lpChunk125_6_9
  · exact lpChunk125_6_10
  · exact lpChunk125_6_11
  · exact lpChunk125_6_12
  · exact lpChunk125_6_13
  · exact lpChunk125_6_14
  · exact lpChunk125_6_15
  · exact lpChunk125_6_16
  · exact lpChunk125_6_17
  · exact lpChunk125_6_18
  · exact lpChunk125_6_19
  · exact lpChunk125_6_20
  · exact lpChunk125_6_21
  · exact lpChunk125_6_22
  · exact lpChunk125_6_23
  · exact lpChunk125_6_24
  · exact lpChunk125_6_25
  · exact lpChunk125_6_26
  · exact lpChunk125_6_27
  · exact lpChunk125_6_28
  · exact lpChunk125_6_29
  · exact lpChunk125_6_30
  · exact lpChunk125_6_31
  · exact lpChunk125_6_32
  · exact lpChunk125_6_33
  · exact lpChunk125_6_34
  · exact lpChunk125_6_35
  · exact lpChunk125_6_36
  · exact lpChunk125_6_37
  · exact lpChunk125_6_38
  · exact lpChunk125_6_39
  · exact lpChunk125_6_40
  · exact lpChunk125_6_41
  · exact lpChunk125_6_42
  · exact lpChunk125_6_43
  · exact lpChunk125_6_44
  · exact lpChunk125_6_45
  · exact lpChunk125_6_46
  · exact lpChunk125_6_47
  · exact lpChunk125_6_48
  · exact lpChunk125_6_49
  · exact lpChunk125_6_50
  · exact lpChunk125_6_51
  · exact lpChunk125_6_52
  · exact lpChunk125_6_53
  · exact lpChunk125_6_54
  · exact lpChunk125_6_55
  · exact lpChunk125_6_56
  · exact lpChunk125_6_57
  · exact lpChunk125_6_58
  · exact lpChunk125_6_59
  · exact lpChunk125_6_60
  · exact lpChunk125_6_61
  · exact lpChunk125_6_62
  · exact lpChunk125_6_63
def lpNode125_6 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_6 := .leaf lpCombo125_6
  (lpPass_from_sparse_chunks tenOrbitShape125 (shapeKnown 10 tenOrbitShape125) lpAssume125_6 lpCombo125_6 (fun j => lpChunkClaim125_6[j]!)
    (by decide +kernel) lpAll125_6 (by decide +kernel))

#print axioms lpNode125_6

end UnionClosedBoundary.FiniteMask
