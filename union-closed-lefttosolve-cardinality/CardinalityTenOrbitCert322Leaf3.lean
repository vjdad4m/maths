import CardinalityTenOrbitCert322Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim322_3 : List ℤ := [-6, -8, -8, -4, -8, -4, -4, 0, -8, -4, -4, 0, -4, 0, 0, 0, -8, -4, -4, 0, -4, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, -29, -23, -22, -8, -22, -8, -8, -3, -23, -8, -8, -3, -8, -3, -3, 0, -23, -8, -8, -3, -8, -3, -3, 0, -8, -3, -3, 0, -3, 0, 0, 0]
private theorem lpChunk322_3_0 : lpChunkValue tenOrbitShape322 lpCombo322_3 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_3_1 : lpChunkValue tenOrbitShape322 lpCombo322_3 1 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_2 : lpChunkValue tenOrbitShape322 lpCombo322_3 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_3 : lpChunkValue tenOrbitShape322 lpCombo322_3 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_4 : lpChunkValue tenOrbitShape322 lpCombo322_3 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_5 : lpChunkValue tenOrbitShape322 lpCombo322_3 5 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_6 : lpChunkValue tenOrbitShape322 lpCombo322_3 6 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_7 : lpChunkValue tenOrbitShape322 lpCombo322_3 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_8 : lpChunkValue tenOrbitShape322 lpCombo322_3 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_9 : lpChunkValue tenOrbitShape322 lpCombo322_3 9 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_10 : lpChunkValue tenOrbitShape322 lpCombo322_3 10 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_11 : lpChunkValue tenOrbitShape322 lpCombo322_3 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_12 : lpChunkValue tenOrbitShape322 lpCombo322_3 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_13 : lpChunkValue tenOrbitShape322 lpCombo322_3 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_14 : lpChunkValue tenOrbitShape322 lpCombo322_3 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_15 : lpChunkValue tenOrbitShape322 lpCombo322_3 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_16 : lpChunkValue tenOrbitShape322 lpCombo322_3 16 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_17 : lpChunkValue tenOrbitShape322 lpCombo322_3 17 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_18 : lpChunkValue tenOrbitShape322 lpCombo322_3 18 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_19 : lpChunkValue tenOrbitShape322 lpCombo322_3 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_20 : lpChunkValue tenOrbitShape322 lpCombo322_3 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_3_21 : lpChunkValue tenOrbitShape322 lpCombo322_3 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_22 : lpChunkValue tenOrbitShape322 lpCombo322_3 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_23 : lpChunkValue tenOrbitShape322 lpCombo322_3 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_24 : lpChunkValue tenOrbitShape322 lpCombo322_3 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_25 : lpChunkValue tenOrbitShape322 lpCombo322_3 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_26 : lpChunkValue tenOrbitShape322 lpCombo322_3 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_27 : lpChunkValue tenOrbitShape322 lpCombo322_3 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_28 : lpChunkValue tenOrbitShape322 lpCombo322_3 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_29 : lpChunkValue tenOrbitShape322 lpCombo322_3 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_30 : lpChunkValue tenOrbitShape322 lpCombo322_3 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_31 : lpChunkValue tenOrbitShape322 lpCombo322_3 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_32 : lpChunkValue tenOrbitShape322 lpCombo322_3 32 = (-29:ℤ) := by decide +kernel
private theorem lpChunk322_3_33 : lpChunkValue tenOrbitShape322 lpCombo322_3 33 = (-23:ℤ) := by decide +kernel
private theorem lpChunk322_3_34 : lpChunkValue tenOrbitShape322 lpCombo322_3 34 = (-22:ℤ) := by decide +kernel
private theorem lpChunk322_3_35 : lpChunkValue tenOrbitShape322 lpCombo322_3 35 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_36 : lpChunkValue tenOrbitShape322 lpCombo322_3 36 = (-22:ℤ) := by decide +kernel
private theorem lpChunk322_3_37 : lpChunkValue tenOrbitShape322 lpCombo322_3 37 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_38 : lpChunkValue tenOrbitShape322 lpCombo322_3 38 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_39 : lpChunkValue tenOrbitShape322 lpCombo322_3 39 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_40 : lpChunkValue tenOrbitShape322 lpCombo322_3 40 = (-23:ℤ) := by decide +kernel
private theorem lpChunk322_3_41 : lpChunkValue tenOrbitShape322 lpCombo322_3 41 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_42 : lpChunkValue tenOrbitShape322 lpCombo322_3 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_43 : lpChunkValue tenOrbitShape322 lpCombo322_3 43 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_44 : lpChunkValue tenOrbitShape322 lpCombo322_3 44 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_45 : lpChunkValue tenOrbitShape322 lpCombo322_3 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_46 : lpChunkValue tenOrbitShape322 lpCombo322_3 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_47 : lpChunkValue tenOrbitShape322 lpCombo322_3 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_48 : lpChunkValue tenOrbitShape322 lpCombo322_3 48 = (-23:ℤ) := by decide +kernel
private theorem lpChunk322_3_49 : lpChunkValue tenOrbitShape322 lpCombo322_3 49 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_50 : lpChunkValue tenOrbitShape322 lpCombo322_3 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_51 : lpChunkValue tenOrbitShape322 lpCombo322_3 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_52 : lpChunkValue tenOrbitShape322 lpCombo322_3 52 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_53 : lpChunkValue tenOrbitShape322 lpCombo322_3 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_54 : lpChunkValue tenOrbitShape322 lpCombo322_3 54 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_55 : lpChunkValue tenOrbitShape322 lpCombo322_3 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_56 : lpChunkValue tenOrbitShape322 lpCombo322_3 56 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_3_57 : lpChunkValue tenOrbitShape322 lpCombo322_3 57 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_58 : lpChunkValue tenOrbitShape322 lpCombo322_3 58 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_59 : lpChunkValue tenOrbitShape322 lpCombo322_3 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_60 : lpChunkValue tenOrbitShape322 lpCombo322_3 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk322_3_61 : lpChunkValue tenOrbitShape322 lpCombo322_3 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_62 : lpChunkValue tenOrbitShape322 lpCombo322_3 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_3_63 : lpChunkValue tenOrbitShape322 lpCombo322_3 63 = (0:ℤ) := by decide +kernel
private theorem lpAll322_3 : ∀ j : Fin 64, lpChunkValue tenOrbitShape322 lpCombo322_3 j.val = lpChunkClaim322_3[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk322_3_0
  · exact lpChunk322_3_1
  · exact lpChunk322_3_2
  · exact lpChunk322_3_3
  · exact lpChunk322_3_4
  · exact lpChunk322_3_5
  · exact lpChunk322_3_6
  · exact lpChunk322_3_7
  · exact lpChunk322_3_8
  · exact lpChunk322_3_9
  · exact lpChunk322_3_10
  · exact lpChunk322_3_11
  · exact lpChunk322_3_12
  · exact lpChunk322_3_13
  · exact lpChunk322_3_14
  · exact lpChunk322_3_15
  · exact lpChunk322_3_16
  · exact lpChunk322_3_17
  · exact lpChunk322_3_18
  · exact lpChunk322_3_19
  · exact lpChunk322_3_20
  · exact lpChunk322_3_21
  · exact lpChunk322_3_22
  · exact lpChunk322_3_23
  · exact lpChunk322_3_24
  · exact lpChunk322_3_25
  · exact lpChunk322_3_26
  · exact lpChunk322_3_27
  · exact lpChunk322_3_28
  · exact lpChunk322_3_29
  · exact lpChunk322_3_30
  · exact lpChunk322_3_31
  · exact lpChunk322_3_32
  · exact lpChunk322_3_33
  · exact lpChunk322_3_34
  · exact lpChunk322_3_35
  · exact lpChunk322_3_36
  · exact lpChunk322_3_37
  · exact lpChunk322_3_38
  · exact lpChunk322_3_39
  · exact lpChunk322_3_40
  · exact lpChunk322_3_41
  · exact lpChunk322_3_42
  · exact lpChunk322_3_43
  · exact lpChunk322_3_44
  · exact lpChunk322_3_45
  · exact lpChunk322_3_46
  · exact lpChunk322_3_47
  · exact lpChunk322_3_48
  · exact lpChunk322_3_49
  · exact lpChunk322_3_50
  · exact lpChunk322_3_51
  · exact lpChunk322_3_52
  · exact lpChunk322_3_53
  · exact lpChunk322_3_54
  · exact lpChunk322_3_55
  · exact lpChunk322_3_56
  · exact lpChunk322_3_57
  · exact lpChunk322_3_58
  · exact lpChunk322_3_59
  · exact lpChunk322_3_60
  · exact lpChunk322_3_61
  · exact lpChunk322_3_62
  · exact lpChunk322_3_63
def lpNode322_3 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_3 := .leaf lpCombo322_3
  (lpPass_from_chunks tenOrbitShape322 (shapeKnown 10 tenOrbitShape322) lpAssume322_3 lpCombo322_3 (fun j => lpChunkClaim322_3[j]!)
    (by decide +kernel) lpAll322_3 (by decide +kernel))

#print axioms lpNode322_3

end UnionClosedBoundary.FiniteMask
