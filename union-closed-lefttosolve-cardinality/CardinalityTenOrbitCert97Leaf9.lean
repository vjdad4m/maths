import CardinalityTenOrbitCert97Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim97_9 : List ℤ := [-13, 0, -2, 0, -28, 0, -28, 0, -10, 0, -1, 0, -29, 0, -27, 0, -12, 0, 0, 0, -29, 0, -25, 0, -3, 0, 0, 0, -20, 0, -3, 0, -10, 0, 0, 0, -27, 0, -27, 0, -3, 0, 0, 0, -20, 0, -3, 0, -3, 0, 0, 0, -20, 0, -3, 0, 0, 0, 0, 0, -9, 0, -3, -7]
private theorem lpChunk97_9_0 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 0 = (-13:ℤ) := by decide +kernel
private theorem lpChunk97_9_1 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_2 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk97_9_3 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_4 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 4 = (-28:ℤ) := by decide +kernel
private theorem lpChunk97_9_5 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_6 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 6 = (-28:ℤ) := by decide +kernel
private theorem lpChunk97_9_7 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_8 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 8 = (-10:ℤ) := by decide +kernel
private theorem lpChunk97_9_9 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_10 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk97_9_11 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_12 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 12 = (-29:ℤ) := by decide +kernel
private theorem lpChunk97_9_13 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_14 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 14 = (-27:ℤ) := by decide +kernel
private theorem lpChunk97_9_15 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_16 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 16 = (-12:ℤ) := by decide +kernel
private theorem lpChunk97_9_17 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_18 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_19 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_20 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 20 = (-29:ℤ) := by decide +kernel
private theorem lpChunk97_9_21 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_22 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 22 = (-25:ℤ) := by decide +kernel
private theorem lpChunk97_9_23 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_24 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_25 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_26 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_27 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_28 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 28 = (-20:ℤ) := by decide +kernel
private theorem lpChunk97_9_29 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_30 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_31 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_32 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 32 = (-10:ℤ) := by decide +kernel
private theorem lpChunk97_9_33 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_34 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_35 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_36 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 36 = (-27:ℤ) := by decide +kernel
private theorem lpChunk97_9_37 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_38 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 38 = (-27:ℤ) := by decide +kernel
private theorem lpChunk97_9_39 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_40 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_41 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_42 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_43 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_44 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 44 = (-20:ℤ) := by decide +kernel
private theorem lpChunk97_9_45 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_46 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_47 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_48 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_49 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_50 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_51 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_52 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 52 = (-20:ℤ) := by decide +kernel
private theorem lpChunk97_9_53 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_54 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 54 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_55 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_56 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_57 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_58 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_59 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_60 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 60 = (-9:ℤ) := by decide +kernel
private theorem lpChunk97_9_61 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk97_9_62 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk97_9_63 : lpSparseChunkValue tenOrbitShape97 lpCombo97_9 63 = (-7:ℤ) := by decide +kernel
private theorem lpAll97_9 : ∀ j : Fin 64, lpSparseChunkValue tenOrbitShape97 lpCombo97_9 j.val = lpChunkClaim97_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk97_9_0
  · exact lpChunk97_9_1
  · exact lpChunk97_9_2
  · exact lpChunk97_9_3
  · exact lpChunk97_9_4
  · exact lpChunk97_9_5
  · exact lpChunk97_9_6
  · exact lpChunk97_9_7
  · exact lpChunk97_9_8
  · exact lpChunk97_9_9
  · exact lpChunk97_9_10
  · exact lpChunk97_9_11
  · exact lpChunk97_9_12
  · exact lpChunk97_9_13
  · exact lpChunk97_9_14
  · exact lpChunk97_9_15
  · exact lpChunk97_9_16
  · exact lpChunk97_9_17
  · exact lpChunk97_9_18
  · exact lpChunk97_9_19
  · exact lpChunk97_9_20
  · exact lpChunk97_9_21
  · exact lpChunk97_9_22
  · exact lpChunk97_9_23
  · exact lpChunk97_9_24
  · exact lpChunk97_9_25
  · exact lpChunk97_9_26
  · exact lpChunk97_9_27
  · exact lpChunk97_9_28
  · exact lpChunk97_9_29
  · exact lpChunk97_9_30
  · exact lpChunk97_9_31
  · exact lpChunk97_9_32
  · exact lpChunk97_9_33
  · exact lpChunk97_9_34
  · exact lpChunk97_9_35
  · exact lpChunk97_9_36
  · exact lpChunk97_9_37
  · exact lpChunk97_9_38
  · exact lpChunk97_9_39
  · exact lpChunk97_9_40
  · exact lpChunk97_9_41
  · exact lpChunk97_9_42
  · exact lpChunk97_9_43
  · exact lpChunk97_9_44
  · exact lpChunk97_9_45
  · exact lpChunk97_9_46
  · exact lpChunk97_9_47
  · exact lpChunk97_9_48
  · exact lpChunk97_9_49
  · exact lpChunk97_9_50
  · exact lpChunk97_9_51
  · exact lpChunk97_9_52
  · exact lpChunk97_9_53
  · exact lpChunk97_9_54
  · exact lpChunk97_9_55
  · exact lpChunk97_9_56
  · exact lpChunk97_9_57
  · exact lpChunk97_9_58
  · exact lpChunk97_9_59
  · exact lpChunk97_9_60
  · exact lpChunk97_9_61
  · exact lpChunk97_9_62
  · exact lpChunk97_9_63
def lpNode97_9 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_9 := .leaf lpCombo97_9
  (lpPass_from_sparse_chunks tenOrbitShape97 (shapeKnown 10 tenOrbitShape97) lpAssume97_9 lpCombo97_9 (fun j => lpChunkClaim97_9[j]!)
    (by decide +kernel) lpAll97_9 (by decide +kernel))

#print axioms lpNode97_9

end UnionClosedBoundary.FiniteMask
