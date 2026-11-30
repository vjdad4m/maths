import CardinalityTenOrbitCert322Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim322_6 : List ℤ := [-5, -10, -10, -11, -9, -10, -10, -11, -9, -9, -10, -12, -6, -8, -8, -1, -9, -10, -10, -11, -6, -8, -8, -1, -6, -8, -8, -1, -2, -2, -2, 0, -9, -10, -10, -11, -6, -8, -8, -1, -6, -8, -8, -1, -2, -2, -2, 0, -6, -8, -8, -1, -2, -2, -2, 0, -2, -2, -2, 0, 0, 0, 0, 0]
private theorem lpChunk322_6_0 : lpChunkValue tenOrbitShape322 lpCombo322_6 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk322_6_1 : lpChunkValue tenOrbitShape322 lpCombo322_6 1 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_2 : lpChunkValue tenOrbitShape322 lpCombo322_6 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_3 : lpChunkValue tenOrbitShape322 lpCombo322_6 3 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_6_4 : lpChunkValue tenOrbitShape322 lpCombo322_6 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_6_5 : lpChunkValue tenOrbitShape322 lpCombo322_6 5 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_6 : lpChunkValue tenOrbitShape322 lpCombo322_6 6 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_7 : lpChunkValue tenOrbitShape322 lpCombo322_6 7 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_6_8 : lpChunkValue tenOrbitShape322 lpCombo322_6 8 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_6_9 : lpChunkValue tenOrbitShape322 lpCombo322_6 9 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_6_10 : lpChunkValue tenOrbitShape322 lpCombo322_6 10 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_11 : lpChunkValue tenOrbitShape322 lpCombo322_6 11 = (-12:ℤ) := by decide +kernel
private theorem lpChunk322_6_12 : lpChunkValue tenOrbitShape322 lpCombo322_6 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_6_13 : lpChunkValue tenOrbitShape322 lpCombo322_6 13 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_14 : lpChunkValue tenOrbitShape322 lpCombo322_6 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_15 : lpChunkValue tenOrbitShape322 lpCombo322_6 15 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_6_16 : lpChunkValue tenOrbitShape322 lpCombo322_6 16 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_6_17 : lpChunkValue tenOrbitShape322 lpCombo322_6 17 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_18 : lpChunkValue tenOrbitShape322 lpCombo322_6 18 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_19 : lpChunkValue tenOrbitShape322 lpCombo322_6 19 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_6_20 : lpChunkValue tenOrbitShape322 lpCombo322_6 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_6_21 : lpChunkValue tenOrbitShape322 lpCombo322_6 21 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_22 : lpChunkValue tenOrbitShape322 lpCombo322_6 22 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_23 : lpChunkValue tenOrbitShape322 lpCombo322_6 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_6_24 : lpChunkValue tenOrbitShape322 lpCombo322_6 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_6_25 : lpChunkValue tenOrbitShape322 lpCombo322_6 25 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_26 : lpChunkValue tenOrbitShape322 lpCombo322_6 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_27 : lpChunkValue tenOrbitShape322 lpCombo322_6 27 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_6_28 : lpChunkValue tenOrbitShape322 lpCombo322_6 28 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_29 : lpChunkValue tenOrbitShape322 lpCombo322_6 29 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_30 : lpChunkValue tenOrbitShape322 lpCombo322_6 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_31 : lpChunkValue tenOrbitShape322 lpCombo322_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_32 : lpChunkValue tenOrbitShape322 lpCombo322_6 32 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_6_33 : lpChunkValue tenOrbitShape322 lpCombo322_6 33 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_34 : lpChunkValue tenOrbitShape322 lpCombo322_6 34 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_6_35 : lpChunkValue tenOrbitShape322 lpCombo322_6 35 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_6_36 : lpChunkValue tenOrbitShape322 lpCombo322_6 36 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_6_37 : lpChunkValue tenOrbitShape322 lpCombo322_6 37 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_38 : lpChunkValue tenOrbitShape322 lpCombo322_6 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_39 : lpChunkValue tenOrbitShape322 lpCombo322_6 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_6_40 : lpChunkValue tenOrbitShape322 lpCombo322_6 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_6_41 : lpChunkValue tenOrbitShape322 lpCombo322_6 41 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_42 : lpChunkValue tenOrbitShape322 lpCombo322_6 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_43 : lpChunkValue tenOrbitShape322 lpCombo322_6 43 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_6_44 : lpChunkValue tenOrbitShape322 lpCombo322_6 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_45 : lpChunkValue tenOrbitShape322 lpCombo322_6 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_46 : lpChunkValue tenOrbitShape322 lpCombo322_6 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_47 : lpChunkValue tenOrbitShape322 lpCombo322_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_48 : lpChunkValue tenOrbitShape322 lpCombo322_6 48 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_6_49 : lpChunkValue tenOrbitShape322 lpCombo322_6 49 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_50 : lpChunkValue tenOrbitShape322 lpCombo322_6 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_6_51 : lpChunkValue tenOrbitShape322 lpCombo322_6 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_6_52 : lpChunkValue tenOrbitShape322 lpCombo322_6 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_53 : lpChunkValue tenOrbitShape322 lpCombo322_6 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_54 : lpChunkValue tenOrbitShape322 lpCombo322_6 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_55 : lpChunkValue tenOrbitShape322 lpCombo322_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_56 : lpChunkValue tenOrbitShape322 lpCombo322_6 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_57 : lpChunkValue tenOrbitShape322 lpCombo322_6 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_58 : lpChunkValue tenOrbitShape322 lpCombo322_6 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_6_59 : lpChunkValue tenOrbitShape322 lpCombo322_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_60 : lpChunkValue tenOrbitShape322 lpCombo322_6 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_61 : lpChunkValue tenOrbitShape322 lpCombo322_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_62 : lpChunkValue tenOrbitShape322 lpCombo322_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_6_63 : lpChunkValue tenOrbitShape322 lpCombo322_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll322_6 : ∀ j : Fin 64, lpChunkValue tenOrbitShape322 lpCombo322_6 j.val = lpChunkClaim322_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk322_6_0
  · exact lpChunk322_6_1
  · exact lpChunk322_6_2
  · exact lpChunk322_6_3
  · exact lpChunk322_6_4
  · exact lpChunk322_6_5
  · exact lpChunk322_6_6
  · exact lpChunk322_6_7
  · exact lpChunk322_6_8
  · exact lpChunk322_6_9
  · exact lpChunk322_6_10
  · exact lpChunk322_6_11
  · exact lpChunk322_6_12
  · exact lpChunk322_6_13
  · exact lpChunk322_6_14
  · exact lpChunk322_6_15
  · exact lpChunk322_6_16
  · exact lpChunk322_6_17
  · exact lpChunk322_6_18
  · exact lpChunk322_6_19
  · exact lpChunk322_6_20
  · exact lpChunk322_6_21
  · exact lpChunk322_6_22
  · exact lpChunk322_6_23
  · exact lpChunk322_6_24
  · exact lpChunk322_6_25
  · exact lpChunk322_6_26
  · exact lpChunk322_6_27
  · exact lpChunk322_6_28
  · exact lpChunk322_6_29
  · exact lpChunk322_6_30
  · exact lpChunk322_6_31
  · exact lpChunk322_6_32
  · exact lpChunk322_6_33
  · exact lpChunk322_6_34
  · exact lpChunk322_6_35
  · exact lpChunk322_6_36
  · exact lpChunk322_6_37
  · exact lpChunk322_6_38
  · exact lpChunk322_6_39
  · exact lpChunk322_6_40
  · exact lpChunk322_6_41
  · exact lpChunk322_6_42
  · exact lpChunk322_6_43
  · exact lpChunk322_6_44
  · exact lpChunk322_6_45
  · exact lpChunk322_6_46
  · exact lpChunk322_6_47
  · exact lpChunk322_6_48
  · exact lpChunk322_6_49
  · exact lpChunk322_6_50
  · exact lpChunk322_6_51
  · exact lpChunk322_6_52
  · exact lpChunk322_6_53
  · exact lpChunk322_6_54
  · exact lpChunk322_6_55
  · exact lpChunk322_6_56
  · exact lpChunk322_6_57
  · exact lpChunk322_6_58
  · exact lpChunk322_6_59
  · exact lpChunk322_6_60
  · exact lpChunk322_6_61
  · exact lpChunk322_6_62
  · exact lpChunk322_6_63
def lpNode322_6 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_6 := .leaf lpCombo322_6
  (lpPass_from_chunks tenOrbitShape322 (shapeKnown 10 tenOrbitShape322) lpAssume322_6 lpCombo322_6 (fun j => lpChunkClaim322_6[j]!)
    (by decide +kernel) lpAll322_6 (by decide +kernel))

#print axioms lpNode322_6

end UnionClosedBoundary.FiniteMask
