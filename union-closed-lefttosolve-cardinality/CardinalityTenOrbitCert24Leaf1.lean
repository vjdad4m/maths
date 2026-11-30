import CardinalityTenOrbitCert24Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim24_1 : List ℤ := [-1, 0, -10, -28, 0, 0, 0, 0, -2, 0, -16, -29, -11, 0, -26, -35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, -17, 0, 0, 0, 0, -4, 0, 0, 0, -10, 0, 0, 0, -4, 0, -18, -24, 0, 0, 0, 0, -10, 0, 0, 0, -12, 0, 0, 0]
private theorem lpChunk24_1_0 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk24_1_1 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_2 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk24_1_3 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 3 = (-28:ℤ) := by decide +kernel
private theorem lpChunk24_1_4 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_5 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_6 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_7 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_8 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk24_1_9 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_10 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 10 = (-16:ℤ) := by decide +kernel
private theorem lpChunk24_1_11 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 11 = (-29:ℤ) := by decide +kernel
private theorem lpChunk24_1_12 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 12 = (-11:ℤ) := by decide +kernel
private theorem lpChunk24_1_13 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_14 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 14 = (-26:ℤ) := by decide +kernel
private theorem lpChunk24_1_15 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 15 = (-35:ℤ) := by decide +kernel
private theorem lpChunk24_1_16 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_17 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_18 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_19 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_20 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_21 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_22 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_23 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_24 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_25 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_26 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_27 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_28 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_29 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_30 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_31 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_32 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_33 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_34 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk24_1_35 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 35 = (-17:ℤ) := by decide +kernel
private theorem lpChunk24_1_36 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_37 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_38 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_39 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_40 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk24_1_41 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_42 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_43 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_44 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 44 = (-10:ℤ) := by decide +kernel
private theorem lpChunk24_1_45 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_46 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_47 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_48 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk24_1_49 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_50 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 50 = (-18:ℤ) := by decide +kernel
private theorem lpChunk24_1_51 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 51 = (-24:ℤ) := by decide +kernel
private theorem lpChunk24_1_52 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_53 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_54 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_55 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_56 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 56 = (-10:ℤ) := by decide +kernel
private theorem lpChunk24_1_57 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_58 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_59 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_60 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 60 = (-12:ℤ) := by decide +kernel
private theorem lpChunk24_1_61 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_62 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk24_1_63 : lpSparseChunkValue tenOrbitShape24 lpCombo24_1 63 = (0:ℤ) := by decide +kernel
private theorem lpAll24_1 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape24 lpCombo24_1 j.val = lpChunkClaim24_1[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk24_1_0
  · exact lpChunk24_1_1
  · exact lpChunk24_1_2
  · exact lpChunk24_1_3
  · exact lpChunk24_1_4
  · exact lpChunk24_1_5
  · exact lpChunk24_1_6
  · exact lpChunk24_1_7
  · exact lpChunk24_1_8
  · exact lpChunk24_1_9
  · exact lpChunk24_1_10
  · exact lpChunk24_1_11
  · exact lpChunk24_1_12
  · exact lpChunk24_1_13
  · exact lpChunk24_1_14
  · exact lpChunk24_1_15
  · exact lpChunk24_1_16
  · exact lpChunk24_1_17
  · exact lpChunk24_1_18
  · exact lpChunk24_1_19
  · exact lpChunk24_1_20
  · exact lpChunk24_1_21
  · exact lpChunk24_1_22
  · exact lpChunk24_1_23
  · exact lpChunk24_1_24
  · exact lpChunk24_1_25
  · exact lpChunk24_1_26
  · exact lpChunk24_1_27
  · exact lpChunk24_1_28
  · exact lpChunk24_1_29
  · exact lpChunk24_1_30
  · exact lpChunk24_1_31
  · exact lpChunk24_1_32
  · exact lpChunk24_1_33
  · exact lpChunk24_1_34
  · exact lpChunk24_1_35
  · exact lpChunk24_1_36
  · exact lpChunk24_1_37
  · exact lpChunk24_1_38
  · exact lpChunk24_1_39
  · exact lpChunk24_1_40
  · exact lpChunk24_1_41
  · exact lpChunk24_1_42
  · exact lpChunk24_1_43
  · exact lpChunk24_1_44
  · exact lpChunk24_1_45
  · exact lpChunk24_1_46
  · exact lpChunk24_1_47
  · exact lpChunk24_1_48
  · exact lpChunk24_1_49
  · exact lpChunk24_1_50
  · exact lpChunk24_1_51
  · exact lpChunk24_1_52
  · exact lpChunk24_1_53
  · exact lpChunk24_1_54
  · exact lpChunk24_1_55
  · exact lpChunk24_1_56
  · exact lpChunk24_1_57
  · exact lpChunk24_1_58
  · exact lpChunk24_1_59
  · exact lpChunk24_1_60
  · exact lpChunk24_1_61
  · exact lpChunk24_1_62
  · exact lpChunk24_1_63
def lpNode24_1 : ShapeUnsat 10 tenOrbitShape24 lpAssume24_1 := .leaf lpCombo24_1
  (lpPass_from_sparse_chunks tenOrbitShape24 (shapeKnown 10 tenOrbitShape24) lpAssume24_1 lpCombo24_1 (fun j => lpChunkClaim24_1[j]!)
    (by decide +kernel) lpAll24_1 (by decide +kernel))

#print axioms lpNode24_1

end UnionClosedBoundary.FiniteMask
