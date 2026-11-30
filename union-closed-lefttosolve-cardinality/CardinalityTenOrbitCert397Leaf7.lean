import CardinalityTenOrbitCert397Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim397_7 : List ℤ := [-2, -9, 0, 0, -4, -6, 0, 0, -5, -8, 0, 0, -8, -6, 0, 0, -1, -2, 0, 0, -2, -1, 0, 0, -2, -1, 0, 0, -1, -1, 0, 0, -3, -8, 0, 0, -4, -8, 0, 0, -5, -7, 0, 0, -2, -2, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk397_7_0 : lpChunkValue tenOrbitShape397 lpCombo397_7 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_7_1 : lpChunkValue tenOrbitShape397 lpCombo397_7 1 = (-9:ℤ) := by decide +kernel
private theorem lpChunk397_7_2 : lpChunkValue tenOrbitShape397 lpCombo397_7 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_3 : lpChunkValue tenOrbitShape397 lpCombo397_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_4 : lpChunkValue tenOrbitShape397 lpCombo397_7 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_7_5 : lpChunkValue tenOrbitShape397 lpCombo397_7 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk397_7_6 : lpChunkValue tenOrbitShape397 lpCombo397_7 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_7 : lpChunkValue tenOrbitShape397 lpCombo397_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_8 : lpChunkValue tenOrbitShape397 lpCombo397_7 8 = (-5:ℤ) := by decide +kernel
private theorem lpChunk397_7_9 : lpChunkValue tenOrbitShape397 lpCombo397_7 9 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_7_10 : lpChunkValue tenOrbitShape397 lpCombo397_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_11 : lpChunkValue tenOrbitShape397 lpCombo397_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_12 : lpChunkValue tenOrbitShape397 lpCombo397_7 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_7_13 : lpChunkValue tenOrbitShape397 lpCombo397_7 13 = (-6:ℤ) := by decide +kernel
private theorem lpChunk397_7_14 : lpChunkValue tenOrbitShape397 lpCombo397_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_15 : lpChunkValue tenOrbitShape397 lpCombo397_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_16 : lpChunkValue tenOrbitShape397 lpCombo397_7 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_17 : lpChunkValue tenOrbitShape397 lpCombo397_7 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_7_18 : lpChunkValue tenOrbitShape397 lpCombo397_7 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_19 : lpChunkValue tenOrbitShape397 lpCombo397_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_20 : lpChunkValue tenOrbitShape397 lpCombo397_7 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_7_21 : lpChunkValue tenOrbitShape397 lpCombo397_7 21 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_22 : lpChunkValue tenOrbitShape397 lpCombo397_7 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_23 : lpChunkValue tenOrbitShape397 lpCombo397_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_24 : lpChunkValue tenOrbitShape397 lpCombo397_7 24 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_7_25 : lpChunkValue tenOrbitShape397 lpCombo397_7 25 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_26 : lpChunkValue tenOrbitShape397 lpCombo397_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_27 : lpChunkValue tenOrbitShape397 lpCombo397_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_28 : lpChunkValue tenOrbitShape397 lpCombo397_7 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_29 : lpChunkValue tenOrbitShape397 lpCombo397_7 29 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_30 : lpChunkValue tenOrbitShape397 lpCombo397_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_31 : lpChunkValue tenOrbitShape397 lpCombo397_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_32 : lpChunkValue tenOrbitShape397 lpCombo397_7 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk397_7_33 : lpChunkValue tenOrbitShape397 lpCombo397_7 33 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_7_34 : lpChunkValue tenOrbitShape397 lpCombo397_7 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_35 : lpChunkValue tenOrbitShape397 lpCombo397_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_36 : lpChunkValue tenOrbitShape397 lpCombo397_7 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_7_37 : lpChunkValue tenOrbitShape397 lpCombo397_7 37 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_7_38 : lpChunkValue tenOrbitShape397 lpCombo397_7 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_39 : lpChunkValue tenOrbitShape397 lpCombo397_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_40 : lpChunkValue tenOrbitShape397 lpCombo397_7 40 = (-5:ℤ) := by decide +kernel
private theorem lpChunk397_7_41 : lpChunkValue tenOrbitShape397 lpCombo397_7 41 = (-7:ℤ) := by decide +kernel
private theorem lpChunk397_7_42 : lpChunkValue tenOrbitShape397 lpCombo397_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_43 : lpChunkValue tenOrbitShape397 lpCombo397_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_44 : lpChunkValue tenOrbitShape397 lpCombo397_7 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_7_45 : lpChunkValue tenOrbitShape397 lpCombo397_7 45 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_7_46 : lpChunkValue tenOrbitShape397 lpCombo397_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_47 : lpChunkValue tenOrbitShape397 lpCombo397_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_48 : lpChunkValue tenOrbitShape397 lpCombo397_7 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_49 : lpChunkValue tenOrbitShape397 lpCombo397_7 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_50 : lpChunkValue tenOrbitShape397 lpCombo397_7 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_51 : lpChunkValue tenOrbitShape397 lpCombo397_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_52 : lpChunkValue tenOrbitShape397 lpCombo397_7 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_53 : lpChunkValue tenOrbitShape397 lpCombo397_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_54 : lpChunkValue tenOrbitShape397 lpCombo397_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_55 : lpChunkValue tenOrbitShape397 lpCombo397_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_56 : lpChunkValue tenOrbitShape397 lpCombo397_7 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_7_57 : lpChunkValue tenOrbitShape397 lpCombo397_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_58 : lpChunkValue tenOrbitShape397 lpCombo397_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_59 : lpChunkValue tenOrbitShape397 lpCombo397_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_60 : lpChunkValue tenOrbitShape397 lpCombo397_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_61 : lpChunkValue tenOrbitShape397 lpCombo397_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_62 : lpChunkValue tenOrbitShape397 lpCombo397_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_7_63 : lpChunkValue tenOrbitShape397 lpCombo397_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll397_7 : ∀ j : Fin 64, lpChunkValue tenOrbitShape397 lpCombo397_7 j.val = lpChunkClaim397_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk397_7_0
  · exact lpChunk397_7_1
  · exact lpChunk397_7_2
  · exact lpChunk397_7_3
  · exact lpChunk397_7_4
  · exact lpChunk397_7_5
  · exact lpChunk397_7_6
  · exact lpChunk397_7_7
  · exact lpChunk397_7_8
  · exact lpChunk397_7_9
  · exact lpChunk397_7_10
  · exact lpChunk397_7_11
  · exact lpChunk397_7_12
  · exact lpChunk397_7_13
  · exact lpChunk397_7_14
  · exact lpChunk397_7_15
  · exact lpChunk397_7_16
  · exact lpChunk397_7_17
  · exact lpChunk397_7_18
  · exact lpChunk397_7_19
  · exact lpChunk397_7_20
  · exact lpChunk397_7_21
  · exact lpChunk397_7_22
  · exact lpChunk397_7_23
  · exact lpChunk397_7_24
  · exact lpChunk397_7_25
  · exact lpChunk397_7_26
  · exact lpChunk397_7_27
  · exact lpChunk397_7_28
  · exact lpChunk397_7_29
  · exact lpChunk397_7_30
  · exact lpChunk397_7_31
  · exact lpChunk397_7_32
  · exact lpChunk397_7_33
  · exact lpChunk397_7_34
  · exact lpChunk397_7_35
  · exact lpChunk397_7_36
  · exact lpChunk397_7_37
  · exact lpChunk397_7_38
  · exact lpChunk397_7_39
  · exact lpChunk397_7_40
  · exact lpChunk397_7_41
  · exact lpChunk397_7_42
  · exact lpChunk397_7_43
  · exact lpChunk397_7_44
  · exact lpChunk397_7_45
  · exact lpChunk397_7_46
  · exact lpChunk397_7_47
  · exact lpChunk397_7_48
  · exact lpChunk397_7_49
  · exact lpChunk397_7_50
  · exact lpChunk397_7_51
  · exact lpChunk397_7_52
  · exact lpChunk397_7_53
  · exact lpChunk397_7_54
  · exact lpChunk397_7_55
  · exact lpChunk397_7_56
  · exact lpChunk397_7_57
  · exact lpChunk397_7_58
  · exact lpChunk397_7_59
  · exact lpChunk397_7_60
  · exact lpChunk397_7_61
  · exact lpChunk397_7_62
  · exact lpChunk397_7_63
def lpNode397_7 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_7 := .leaf lpCombo397_7
  (lpPass_from_chunks tenOrbitShape397 (shapeKnown 10 tenOrbitShape397) lpAssume397_7 lpCombo397_7 (fun j => lpChunkClaim397_7[j]!)
    (by decide +kernel) lpAll397_7 (by decide +kernel))

#print axioms lpNode397_7

end UnionClosedBoundary.FiniteMask
