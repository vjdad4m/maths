import CardinalityTenOrbitCert9Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim9_3 : List ℤ := [-1, -8, -8, -27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, -63, -63, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, -10, -56]
private theorem lpChunk9_3_0 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk9_3_1 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk9_3_2 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk9_3_3 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 3 = (-27:ℤ) := by decide +kernel
private theorem lpChunk9_3_4 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_5 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_6 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_7 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_8 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_9 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_10 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_11 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_12 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_13 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_14 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_15 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk9_3_16 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_17 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_18 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_19 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_20 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_21 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_22 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_23 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_24 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_25 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_26 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_27 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_28 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_29 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_30 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_31 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_32 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_33 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_34 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_35 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_36 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_37 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_38 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_39 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_40 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_41 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_42 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_43 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_44 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_45 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_46 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_47 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_48 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 48 = (-24:ℤ) := by decide +kernel
private theorem lpChunk9_3_49 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 49 = (-63:ℤ) := by decide +kernel
private theorem lpChunk9_3_50 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 50 = (-63:ℤ) := by decide +kernel
private theorem lpChunk9_3_51 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 51 = (-120:ℤ) := by decide +kernel
private theorem lpChunk9_3_52 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_53 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_54 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_55 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_56 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_57 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_58 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_59 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_60 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk9_3_61 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 61 = (-10:ℤ) := by decide +kernel
private theorem lpChunk9_3_62 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 62 = (-10:ℤ) := by decide +kernel
private theorem lpChunk9_3_63 : lpSparseChunkValue tenOrbitShape9 lpCombo9_3 63 = (-56:ℤ) := by decide +kernel
private theorem lpAll9_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape9 lpCombo9_3 j.val = lpChunkClaim9_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk9_3_0
  · exact lpChunk9_3_1
  · exact lpChunk9_3_2
  · exact lpChunk9_3_3
  · exact lpChunk9_3_4
  · exact lpChunk9_3_5
  · exact lpChunk9_3_6
  · exact lpChunk9_3_7
  · exact lpChunk9_3_8
  · exact lpChunk9_3_9
  · exact lpChunk9_3_10
  · exact lpChunk9_3_11
  · exact lpChunk9_3_12
  · exact lpChunk9_3_13
  · exact lpChunk9_3_14
  · exact lpChunk9_3_15
  · exact lpChunk9_3_16
  · exact lpChunk9_3_17
  · exact lpChunk9_3_18
  · exact lpChunk9_3_19
  · exact lpChunk9_3_20
  · exact lpChunk9_3_21
  · exact lpChunk9_3_22
  · exact lpChunk9_3_23
  · exact lpChunk9_3_24
  · exact lpChunk9_3_25
  · exact lpChunk9_3_26
  · exact lpChunk9_3_27
  · exact lpChunk9_3_28
  · exact lpChunk9_3_29
  · exact lpChunk9_3_30
  · exact lpChunk9_3_31
  · exact lpChunk9_3_32
  · exact lpChunk9_3_33
  · exact lpChunk9_3_34
  · exact lpChunk9_3_35
  · exact lpChunk9_3_36
  · exact lpChunk9_3_37
  · exact lpChunk9_3_38
  · exact lpChunk9_3_39
  · exact lpChunk9_3_40
  · exact lpChunk9_3_41
  · exact lpChunk9_3_42
  · exact lpChunk9_3_43
  · exact lpChunk9_3_44
  · exact lpChunk9_3_45
  · exact lpChunk9_3_46
  · exact lpChunk9_3_47
  · exact lpChunk9_3_48
  · exact lpChunk9_3_49
  · exact lpChunk9_3_50
  · exact lpChunk9_3_51
  · exact lpChunk9_3_52
  · exact lpChunk9_3_53
  · exact lpChunk9_3_54
  · exact lpChunk9_3_55
  · exact lpChunk9_3_56
  · exact lpChunk9_3_57
  · exact lpChunk9_3_58
  · exact lpChunk9_3_59
  · exact lpChunk9_3_60
  · exact lpChunk9_3_61
  · exact lpChunk9_3_62
  · exact lpChunk9_3_63
def lpNode9_3 : ShapeUnsat 10 tenOrbitShape9 lpAssume9_3 := .leaf lpCombo9_3
  (lpPass_from_sparse_chunks tenOrbitShape9 (shapeKnown 10 tenOrbitShape9) lpAssume9_3 lpCombo9_3 (fun j => lpChunkClaim9_3[j]!)
    (by decide +kernel) lpAll9_3 (by decide +kernel))

#print axioms lpNode9_3

end UnionClosedBoundary.FiniteMask
