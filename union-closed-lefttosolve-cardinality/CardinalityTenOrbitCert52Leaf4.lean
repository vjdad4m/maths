import CardinalityTenOrbitCert52Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim52_4 : List ℤ := [-4, -3, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -16, -13, 0, 0, -14, 0, 0, 0, -13, 0, 0, 0, -5, 0, 0, 0, -17, -12, 0, 0, -14, 0, 0, 0, -14, 0, 0, 0, -5, 0, 0, 0, -50, -45, 0, 0, -43, 0, 0, 0, -42, 0, 0, 0, -30, -5, 0, -16]
private theorem lpChunk52_4_0 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk52_4_1 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 1 = (-3:ℤ) := by decide +kernel
private theorem lpChunk52_4_2 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_3 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_4 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk52_4_5 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_6 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_7 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_8 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk52_4_9 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_10 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_11 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_12 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_13 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_14 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_15 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_16 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 16 = (-16:ℤ) := by decide +kernel
private theorem lpChunk52_4_17 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 17 = (-13:ℤ) := by decide +kernel
private theorem lpChunk52_4_18 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_19 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_20 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk52_4_21 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_22 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_23 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_24 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 24 = (-13:ℤ) := by decide +kernel
private theorem lpChunk52_4_25 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_26 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_27 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_28 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 28 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_4_29 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_30 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_31 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_32 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 32 = (-17:ℤ) := by decide +kernel
private theorem lpChunk52_4_33 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 33 = (-12:ℤ) := by decide +kernel
private theorem lpChunk52_4_34 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_35 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_36 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 36 = (-14:ℤ) := by decide +kernel
private theorem lpChunk52_4_37 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_38 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_39 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_40 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 40 = (-14:ℤ) := by decide +kernel
private theorem lpChunk52_4_41 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_42 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_43 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_44 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_4_45 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_46 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_47 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_48 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 48 = (-50:ℤ) := by decide +kernel
private theorem lpChunk52_4_49 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 49 = (-45:ℤ) := by decide +kernel
private theorem lpChunk52_4_50 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_51 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_52 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 52 = (-43:ℤ) := by decide +kernel
private theorem lpChunk52_4_53 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_54 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_55 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_56 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 56 = (-42:ℤ) := by decide +kernel
private theorem lpChunk52_4_57 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_58 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_59 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_60 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 60 = (-30:ℤ) := by decide +kernel
private theorem lpChunk52_4_61 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk52_4_62 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk52_4_63 : lpSparseChunkValue tenOrbitShape52 lpCombo52_4 63 = (-16:ℤ) := by decide +kernel
private theorem lpAll52_4 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape52 lpCombo52_4 j.val = lpChunkClaim52_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk52_4_0
  · exact lpChunk52_4_1
  · exact lpChunk52_4_2
  · exact lpChunk52_4_3
  · exact lpChunk52_4_4
  · exact lpChunk52_4_5
  · exact lpChunk52_4_6
  · exact lpChunk52_4_7
  · exact lpChunk52_4_8
  · exact lpChunk52_4_9
  · exact lpChunk52_4_10
  · exact lpChunk52_4_11
  · exact lpChunk52_4_12
  · exact lpChunk52_4_13
  · exact lpChunk52_4_14
  · exact lpChunk52_4_15
  · exact lpChunk52_4_16
  · exact lpChunk52_4_17
  · exact lpChunk52_4_18
  · exact lpChunk52_4_19
  · exact lpChunk52_4_20
  · exact lpChunk52_4_21
  · exact lpChunk52_4_22
  · exact lpChunk52_4_23
  · exact lpChunk52_4_24
  · exact lpChunk52_4_25
  · exact lpChunk52_4_26
  · exact lpChunk52_4_27
  · exact lpChunk52_4_28
  · exact lpChunk52_4_29
  · exact lpChunk52_4_30
  · exact lpChunk52_4_31
  · exact lpChunk52_4_32
  · exact lpChunk52_4_33
  · exact lpChunk52_4_34
  · exact lpChunk52_4_35
  · exact lpChunk52_4_36
  · exact lpChunk52_4_37
  · exact lpChunk52_4_38
  · exact lpChunk52_4_39
  · exact lpChunk52_4_40
  · exact lpChunk52_4_41
  · exact lpChunk52_4_42
  · exact lpChunk52_4_43
  · exact lpChunk52_4_44
  · exact lpChunk52_4_45
  · exact lpChunk52_4_46
  · exact lpChunk52_4_47
  · exact lpChunk52_4_48
  · exact lpChunk52_4_49
  · exact lpChunk52_4_50
  · exact lpChunk52_4_51
  · exact lpChunk52_4_52
  · exact lpChunk52_4_53
  · exact lpChunk52_4_54
  · exact lpChunk52_4_55
  · exact lpChunk52_4_56
  · exact lpChunk52_4_57
  · exact lpChunk52_4_58
  · exact lpChunk52_4_59
  · exact lpChunk52_4_60
  · exact lpChunk52_4_61
  · exact lpChunk52_4_62
  · exact lpChunk52_4_63
def lpNode52_4 : ShapeUnsat 10 tenOrbitShape52 lpAssume52_4 := .leaf lpCombo52_4
  (lpPass_from_sparse_chunks tenOrbitShape52 (shapeKnown 10 tenOrbitShape52) lpAssume52_4 lpCombo52_4 (fun j => lpChunkClaim52_4[j]!)
    (by decide +kernel) lpAll52_4 (by decide +kernel))

#print axioms lpNode52_4

end UnionClosedBoundary.FiniteMask
