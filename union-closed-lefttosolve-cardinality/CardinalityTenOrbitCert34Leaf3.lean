import CardinalityTenOrbitCert34Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim34_3 : List ℤ := [-38, 0, -30, 0, -28, 0, -16, 0, -31, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -75, 0, -45, 0, -29, 0, 0, 0, -28, 0, 0, 0, 0, 0, -9, -10]
private theorem lpChunk34_3_0 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 0 = (-38:ℤ) := by decide +kernel
private theorem lpChunk34_3_1 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_2 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 2 = (-30:ℤ) := by decide +kernel
private theorem lpChunk34_3_3 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_4 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 4 = (-28:ℤ) := by decide +kernel
private theorem lpChunk34_3_5 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_6 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk34_3_7 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_8 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 8 = (-31:ℤ) := by decide +kernel
private theorem lpChunk34_3_9 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_10 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 10 = (-8:ℤ) := by decide +kernel
private theorem lpChunk34_3_11 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_12 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk34_3_13 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_14 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_15 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_16 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_17 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_18 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_19 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_20 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_21 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_22 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_23 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_24 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_25 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_26 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_27 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_28 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_29 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_30 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_31 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_32 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_33 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_34 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_35 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_36 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_37 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_38 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_39 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_40 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_41 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_42 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_43 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_44 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_45 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_46 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_47 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_48 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 48 = (-75:ℤ) := by decide +kernel
private theorem lpChunk34_3_49 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_50 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 50 = (-45:ℤ) := by decide +kernel
private theorem lpChunk34_3_51 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_52 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 52 = (-29:ℤ) := by decide +kernel
private theorem lpChunk34_3_53 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_54 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_55 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_56 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 56 = (-28:ℤ) := by decide +kernel
private theorem lpChunk34_3_57 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_58 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_59 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_60 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_61 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk34_3_62 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 62 = (-9:ℤ) := by decide +kernel
private theorem lpChunk34_3_63 : lpSparseChunkValue tenOrbitShape34 lpCombo34_3 63 = (-10:ℤ) := by decide +kernel
private theorem lpAll34_3 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape34 lpCombo34_3 j.val = lpChunkClaim34_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk34_3_0
  · exact lpChunk34_3_1
  · exact lpChunk34_3_2
  · exact lpChunk34_3_3
  · exact lpChunk34_3_4
  · exact lpChunk34_3_5
  · exact lpChunk34_3_6
  · exact lpChunk34_3_7
  · exact lpChunk34_3_8
  · exact lpChunk34_3_9
  · exact lpChunk34_3_10
  · exact lpChunk34_3_11
  · exact lpChunk34_3_12
  · exact lpChunk34_3_13
  · exact lpChunk34_3_14
  · exact lpChunk34_3_15
  · exact lpChunk34_3_16
  · exact lpChunk34_3_17
  · exact lpChunk34_3_18
  · exact lpChunk34_3_19
  · exact lpChunk34_3_20
  · exact lpChunk34_3_21
  · exact lpChunk34_3_22
  · exact lpChunk34_3_23
  · exact lpChunk34_3_24
  · exact lpChunk34_3_25
  · exact lpChunk34_3_26
  · exact lpChunk34_3_27
  · exact lpChunk34_3_28
  · exact lpChunk34_3_29
  · exact lpChunk34_3_30
  · exact lpChunk34_3_31
  · exact lpChunk34_3_32
  · exact lpChunk34_3_33
  · exact lpChunk34_3_34
  · exact lpChunk34_3_35
  · exact lpChunk34_3_36
  · exact lpChunk34_3_37
  · exact lpChunk34_3_38
  · exact lpChunk34_3_39
  · exact lpChunk34_3_40
  · exact lpChunk34_3_41
  · exact lpChunk34_3_42
  · exact lpChunk34_3_43
  · exact lpChunk34_3_44
  · exact lpChunk34_3_45
  · exact lpChunk34_3_46
  · exact lpChunk34_3_47
  · exact lpChunk34_3_48
  · exact lpChunk34_3_49
  · exact lpChunk34_3_50
  · exact lpChunk34_3_51
  · exact lpChunk34_3_52
  · exact lpChunk34_3_53
  · exact lpChunk34_3_54
  · exact lpChunk34_3_55
  · exact lpChunk34_3_56
  · exact lpChunk34_3_57
  · exact lpChunk34_3_58
  · exact lpChunk34_3_59
  · exact lpChunk34_3_60
  · exact lpChunk34_3_61
  · exact lpChunk34_3_62
  · exact lpChunk34_3_63
def lpNode34_3 : ShapeUnsat 10 tenOrbitShape34 lpAssume34_3 := .leaf lpCombo34_3
  (lpPass_from_sparse_chunks tenOrbitShape34 (shapeKnown 10 tenOrbitShape34) lpAssume34_3 lpCombo34_3 (fun j => lpChunkClaim34_3[j]!)
    (by decide +kernel) lpAll34_3 (by decide +kernel))

#print axioms lpNode34_3

end UnionClosedBoundary.FiniteMask
