import CardinalityTenOrbitCert7Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim7_5 : List ℤ := [-1, -23, -6, -47, 0, 0, 0, 0, 0, -23, -6, -34, -5, -32, -8, -41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, -53, -19, -65, 0, 0, 0, 0, -5, -7, -3, -8, -6, -16, -4, -19]
private theorem lpChunk7_5_0 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk7_5_1 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 1 = (-23:ℤ) := by decide +kernel
private theorem lpChunk7_5_2 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 2 = (-6:ℤ) := by decide +kernel
private theorem lpChunk7_5_3 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 3 = (-47:ℤ) := by decide +kernel
private theorem lpChunk7_5_4 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_5 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_6 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_7 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_8 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_9 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 9 = (-23:ℤ) := by decide +kernel
private theorem lpChunk7_5_10 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 10 = (-6:ℤ) := by decide +kernel
private theorem lpChunk7_5_11 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 11 = (-34:ℤ) := by decide +kernel
private theorem lpChunk7_5_12 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 12 = (-5:ℤ) := by decide +kernel
private theorem lpChunk7_5_13 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 13 = (-32:ℤ) := by decide +kernel
private theorem lpChunk7_5_14 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_5_15 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 15 = (-41:ℤ) := by decide +kernel
private theorem lpChunk7_5_16 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_17 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_18 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_19 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_20 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_21 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_22 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_23 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_24 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_25 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_26 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_27 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_28 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_29 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_30 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_31 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_32 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_33 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_34 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_35 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_36 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_37 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_38 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_39 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_40 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_41 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_42 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_43 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_44 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_45 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_46 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_47 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_48 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk7_5_49 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 49 = (-53:ℤ) := by decide +kernel
private theorem lpChunk7_5_50 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 50 = (-19:ℤ) := by decide +kernel
private theorem lpChunk7_5_51 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 51 = (-65:ℤ) := by decide +kernel
private theorem lpChunk7_5_52 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_53 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_54 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_55 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk7_5_56 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk7_5_57 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 57 = (-7:ℤ) := by decide +kernel
private theorem lpChunk7_5_58 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 58 = (-3:ℤ) := by decide +kernel
private theorem lpChunk7_5_59 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 59 = (-8:ℤ) := by decide +kernel
private theorem lpChunk7_5_60 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 60 = (-6:ℤ) := by decide +kernel
private theorem lpChunk7_5_61 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 61 = (-16:ℤ) := by decide +kernel
private theorem lpChunk7_5_62 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk7_5_63 : lpSparseChunkValue tenOrbitShape7 lpCombo7_5 63 = (-19:ℤ) := by decide +kernel
private theorem lpAll7_5 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape7 lpCombo7_5 j.val = lpChunkClaim7_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk7_5_0
  · exact lpChunk7_5_1
  · exact lpChunk7_5_2
  · exact lpChunk7_5_3
  · exact lpChunk7_5_4
  · exact lpChunk7_5_5
  · exact lpChunk7_5_6
  · exact lpChunk7_5_7
  · exact lpChunk7_5_8
  · exact lpChunk7_5_9
  · exact lpChunk7_5_10
  · exact lpChunk7_5_11
  · exact lpChunk7_5_12
  · exact lpChunk7_5_13
  · exact lpChunk7_5_14
  · exact lpChunk7_5_15
  · exact lpChunk7_5_16
  · exact lpChunk7_5_17
  · exact lpChunk7_5_18
  · exact lpChunk7_5_19
  · exact lpChunk7_5_20
  · exact lpChunk7_5_21
  · exact lpChunk7_5_22
  · exact lpChunk7_5_23
  · exact lpChunk7_5_24
  · exact lpChunk7_5_25
  · exact lpChunk7_5_26
  · exact lpChunk7_5_27
  · exact lpChunk7_5_28
  · exact lpChunk7_5_29
  · exact lpChunk7_5_30
  · exact lpChunk7_5_31
  · exact lpChunk7_5_32
  · exact lpChunk7_5_33
  · exact lpChunk7_5_34
  · exact lpChunk7_5_35
  · exact lpChunk7_5_36
  · exact lpChunk7_5_37
  · exact lpChunk7_5_38
  · exact lpChunk7_5_39
  · exact lpChunk7_5_40
  · exact lpChunk7_5_41
  · exact lpChunk7_5_42
  · exact lpChunk7_5_43
  · exact lpChunk7_5_44
  · exact lpChunk7_5_45
  · exact lpChunk7_5_46
  · exact lpChunk7_5_47
  · exact lpChunk7_5_48
  · exact lpChunk7_5_49
  · exact lpChunk7_5_50
  · exact lpChunk7_5_51
  · exact lpChunk7_5_52
  · exact lpChunk7_5_53
  · exact lpChunk7_5_54
  · exact lpChunk7_5_55
  · exact lpChunk7_5_56
  · exact lpChunk7_5_57
  · exact lpChunk7_5_58
  · exact lpChunk7_5_59
  · exact lpChunk7_5_60
  · exact lpChunk7_5_61
  · exact lpChunk7_5_62
  · exact lpChunk7_5_63
def lpNode7_5 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_5 := .leaf lpCombo7_5
  (lpPass_from_sparse_chunks tenOrbitShape7 (shapeKnown 10 tenOrbitShape7) lpAssume7_5 lpCombo7_5 (fun j => lpChunkClaim7_5[j]!)
    (by decide +kernel) lpAll7_5 (by decide +kernel))

#print axioms lpNode7_5

end UnionClosedBoundary.FiniteMask
