import CardinalityTenOrbitCert118Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim118_5 : List ℤ := [-7, -17, -16, -19, 0, 0, 0, 0, -13, -10, -10, -3, 0, 0, 0, 0, -16, -17, -16, -9, 0, 0, 0, 0, -10, -2, -2, 0, 0, 0, 0, 0, -16, -18, -15, -10, 0, 0, 0, 0, -10, -2, -2, 0, 0, 0, 0, 0, -15, -10, -9, -1, 0, 0, 0, 0, -4, 0, 0, 0, -1, 0, 0, 0]
private theorem lpChunk118_5_0 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk118_5_1 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 1 = (-17:ℤ) := by decide +kernel
private theorem lpChunk118_5_2 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 2 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_5_3 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 3 = (-19:ℤ) := by decide +kernel
private theorem lpChunk118_5_4 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_5 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_6 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_7 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_8 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 8 = (-13:ℤ) := by decide +kernel
private theorem lpChunk118_5_9 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 9 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_5_10 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_5_11 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 11 = (-3:ℤ) := by decide +kernel
private theorem lpChunk118_5_12 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_13 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_14 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_15 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_16 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 16 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_5_17 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 17 = (-17:ℤ) := by decide +kernel
private theorem lpChunk118_5_18 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 18 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_5_19 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 19 = (-9:ℤ) := by decide +kernel
private theorem lpChunk118_5_20 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_21 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_22 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_23 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_24 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 24 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_5_25 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_5_26 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_5_27 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_28 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_29 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_30 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_31 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_32 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 32 = (-16:ℤ) := by decide +kernel
private theorem lpChunk118_5_33 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 33 = (-18:ℤ) := by decide +kernel
private theorem lpChunk118_5_34 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 34 = (-15:ℤ) := by decide +kernel
private theorem lpChunk118_5_35 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 35 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_5_36 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_37 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_38 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_39 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_40 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 40 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_5_41 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_5_42 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk118_5_43 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_44 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_45 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_46 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_47 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_48 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 48 = (-15:ℤ) := by decide +kernel
private theorem lpChunk118_5_49 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 49 = (-10:ℤ) := by decide +kernel
private theorem lpChunk118_5_50 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 50 = (-9:ℤ) := by decide +kernel
private theorem lpChunk118_5_51 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk118_5_52 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_53 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_54 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_55 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_56 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 56 = (-4:ℤ) := by decide +kernel
private theorem lpChunk118_5_57 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_58 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_59 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_60 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk118_5_61 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_62 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk118_5_63 : lpSparseChunkValue tenOrbitShape118 lpCombo118_5 63 = (0:ℤ) := by decide +kernel
private theorem lpAll118_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape118 lpCombo118_5 j.val = lpChunkClaim118_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk118_5_0
  · exact lpChunk118_5_1
  · exact lpChunk118_5_2
  · exact lpChunk118_5_3
  · exact lpChunk118_5_4
  · exact lpChunk118_5_5
  · exact lpChunk118_5_6
  · exact lpChunk118_5_7
  · exact lpChunk118_5_8
  · exact lpChunk118_5_9
  · exact lpChunk118_5_10
  · exact lpChunk118_5_11
  · exact lpChunk118_5_12
  · exact lpChunk118_5_13
  · exact lpChunk118_5_14
  · exact lpChunk118_5_15
  · exact lpChunk118_5_16
  · exact lpChunk118_5_17
  · exact lpChunk118_5_18
  · exact lpChunk118_5_19
  · exact lpChunk118_5_20
  · exact lpChunk118_5_21
  · exact lpChunk118_5_22
  · exact lpChunk118_5_23
  · exact lpChunk118_5_24
  · exact lpChunk118_5_25
  · exact lpChunk118_5_26
  · exact lpChunk118_5_27
  · exact lpChunk118_5_28
  · exact lpChunk118_5_29
  · exact lpChunk118_5_30
  · exact lpChunk118_5_31
  · exact lpChunk118_5_32
  · exact lpChunk118_5_33
  · exact lpChunk118_5_34
  · exact lpChunk118_5_35
  · exact lpChunk118_5_36
  · exact lpChunk118_5_37
  · exact lpChunk118_5_38
  · exact lpChunk118_5_39
  · exact lpChunk118_5_40
  · exact lpChunk118_5_41
  · exact lpChunk118_5_42
  · exact lpChunk118_5_43
  · exact lpChunk118_5_44
  · exact lpChunk118_5_45
  · exact lpChunk118_5_46
  · exact lpChunk118_5_47
  · exact lpChunk118_5_48
  · exact lpChunk118_5_49
  · exact lpChunk118_5_50
  · exact lpChunk118_5_51
  · exact lpChunk118_5_52
  · exact lpChunk118_5_53
  · exact lpChunk118_5_54
  · exact lpChunk118_5_55
  · exact lpChunk118_5_56
  · exact lpChunk118_5_57
  · exact lpChunk118_5_58
  · exact lpChunk118_5_59
  · exact lpChunk118_5_60
  · exact lpChunk118_5_61
  · exact lpChunk118_5_62
  · exact lpChunk118_5_63
def lpNode118_5 : ShapeUnsat 10 tenOrbitShape118 lpAssume118_5 := .leaf lpCombo118_5
  (lpPass_from_sparse_chunks tenOrbitShape118 (shapeKnown 10 tenOrbitShape118) lpAssume118_5 lpCombo118_5 (fun j => lpChunkClaim118_5[j]!)
    (by decide +kernel) lpAll118_5 (by decide +kernel))

#print axioms lpNode118_5

end UnionClosedBoundary.FiniteMask
