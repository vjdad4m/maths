import CardinalityTenOrbitCert397Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim397_5 : List ℤ := [-1, -2, 0, 0, -11, -10, 0, 0, -4, -2, 0, 0, -15, -8, 0, 0, -4, -2, 0, 0, -15, -8, 0, 0, -3, 0, 0, 0, -10, 0, 0, 0, -4, -2, 0, 0, -15, -15, 0, 0, -3, 0, 0, 0, -10, 0, 0, 0, -3, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, -8, -9, 0, -20]
private theorem lpChunk397_5_0 : lpChunkValue tenOrbitShape397 lpCombo397_5 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_5_1 : lpChunkValue tenOrbitShape397 lpCombo397_5 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_5_2 : lpChunkValue tenOrbitShape397 lpCombo397_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_3 : lpChunkValue tenOrbitShape397 lpCombo397_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_4 : lpChunkValue tenOrbitShape397 lpCombo397_5 4 = (-11:ℤ) := by decide +kernel
private theorem lpChunk397_5_5 : lpChunkValue tenOrbitShape397 lpCombo397_5 5 = (-10:ℤ) := by decide +kernel
private theorem lpChunk397_5_6 : lpChunkValue tenOrbitShape397 lpCombo397_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_7 : lpChunkValue tenOrbitShape397 lpCombo397_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_8 : lpChunkValue tenOrbitShape397 lpCombo397_5 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_5_9 : lpChunkValue tenOrbitShape397 lpCombo397_5 9 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_5_10 : lpChunkValue tenOrbitShape397 lpCombo397_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_11 : lpChunkValue tenOrbitShape397 lpCombo397_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_12 : lpChunkValue tenOrbitShape397 lpCombo397_5 12 = (-15:ℤ) := by decide +kernel
private theorem lpChunk397_5_13 : lpChunkValue tenOrbitShape397 lpCombo397_5 13 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_5_14 : lpChunkValue tenOrbitShape397 lpCombo397_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_15 : lpChunkValue tenOrbitShape397 lpCombo397_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_16 : lpChunkValue tenOrbitShape397 lpCombo397_5 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_5_17 : lpChunkValue tenOrbitShape397 lpCombo397_5 17 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_5_18 : lpChunkValue tenOrbitShape397 lpCombo397_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_19 : lpChunkValue tenOrbitShape397 lpCombo397_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_20 : lpChunkValue tenOrbitShape397 lpCombo397_5 20 = (-15:ℤ) := by decide +kernel
private theorem lpChunk397_5_21 : lpChunkValue tenOrbitShape397 lpCombo397_5 21 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_5_22 : lpChunkValue tenOrbitShape397 lpCombo397_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_23 : lpChunkValue tenOrbitShape397 lpCombo397_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_24 : lpChunkValue tenOrbitShape397 lpCombo397_5 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk397_5_25 : lpChunkValue tenOrbitShape397 lpCombo397_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_26 : lpChunkValue tenOrbitShape397 lpCombo397_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_27 : lpChunkValue tenOrbitShape397 lpCombo397_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_28 : lpChunkValue tenOrbitShape397 lpCombo397_5 28 = (-10:ℤ) := by decide +kernel
private theorem lpChunk397_5_29 : lpChunkValue tenOrbitShape397 lpCombo397_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_30 : lpChunkValue tenOrbitShape397 lpCombo397_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_31 : lpChunkValue tenOrbitShape397 lpCombo397_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_32 : lpChunkValue tenOrbitShape397 lpCombo397_5 32 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_5_33 : lpChunkValue tenOrbitShape397 lpCombo397_5 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_5_34 : lpChunkValue tenOrbitShape397 lpCombo397_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_35 : lpChunkValue tenOrbitShape397 lpCombo397_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_36 : lpChunkValue tenOrbitShape397 lpCombo397_5 36 = (-15:ℤ) := by decide +kernel
private theorem lpChunk397_5_37 : lpChunkValue tenOrbitShape397 lpCombo397_5 37 = (-15:ℤ) := by decide +kernel
private theorem lpChunk397_5_38 : lpChunkValue tenOrbitShape397 lpCombo397_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_39 : lpChunkValue tenOrbitShape397 lpCombo397_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_40 : lpChunkValue tenOrbitShape397 lpCombo397_5 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk397_5_41 : lpChunkValue tenOrbitShape397 lpCombo397_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_42 : lpChunkValue tenOrbitShape397 lpCombo397_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_43 : lpChunkValue tenOrbitShape397 lpCombo397_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_44 : lpChunkValue tenOrbitShape397 lpCombo397_5 44 = (-10:ℤ) := by decide +kernel
private theorem lpChunk397_5_45 : lpChunkValue tenOrbitShape397 lpCombo397_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_46 : lpChunkValue tenOrbitShape397 lpCombo397_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_47 : lpChunkValue tenOrbitShape397 lpCombo397_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_48 : lpChunkValue tenOrbitShape397 lpCombo397_5 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk397_5_49 : lpChunkValue tenOrbitShape397 lpCombo397_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_50 : lpChunkValue tenOrbitShape397 lpCombo397_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_51 : lpChunkValue tenOrbitShape397 lpCombo397_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_52 : lpChunkValue tenOrbitShape397 lpCombo397_5 52 = (-10:ℤ) := by decide +kernel
private theorem lpChunk397_5_53 : lpChunkValue tenOrbitShape397 lpCombo397_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_54 : lpChunkValue tenOrbitShape397 lpCombo397_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_55 : lpChunkValue tenOrbitShape397 lpCombo397_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_56 : lpChunkValue tenOrbitShape397 lpCombo397_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_57 : lpChunkValue tenOrbitShape397 lpCombo397_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_58 : lpChunkValue tenOrbitShape397 lpCombo397_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_59 : lpChunkValue tenOrbitShape397 lpCombo397_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_60 : lpChunkValue tenOrbitShape397 lpCombo397_5 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_5_61 : lpChunkValue tenOrbitShape397 lpCombo397_5 61 = (-9:ℤ) := by decide +kernel
private theorem lpChunk397_5_62 : lpChunkValue tenOrbitShape397 lpCombo397_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_5_63 : lpChunkValue tenOrbitShape397 lpCombo397_5 63 = (-20:ℤ) := by decide +kernel
private theorem lpAll397_5 : ∀ j : Fin 64, lpChunkValue tenOrbitShape397 lpCombo397_5 j.val = lpChunkClaim397_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk397_5_0
  · exact lpChunk397_5_1
  · exact lpChunk397_5_2
  · exact lpChunk397_5_3
  · exact lpChunk397_5_4
  · exact lpChunk397_5_5
  · exact lpChunk397_5_6
  · exact lpChunk397_5_7
  · exact lpChunk397_5_8
  · exact lpChunk397_5_9
  · exact lpChunk397_5_10
  · exact lpChunk397_5_11
  · exact lpChunk397_5_12
  · exact lpChunk397_5_13
  · exact lpChunk397_5_14
  · exact lpChunk397_5_15
  · exact lpChunk397_5_16
  · exact lpChunk397_5_17
  · exact lpChunk397_5_18
  · exact lpChunk397_5_19
  · exact lpChunk397_5_20
  · exact lpChunk397_5_21
  · exact lpChunk397_5_22
  · exact lpChunk397_5_23
  · exact lpChunk397_5_24
  · exact lpChunk397_5_25
  · exact lpChunk397_5_26
  · exact lpChunk397_5_27
  · exact lpChunk397_5_28
  · exact lpChunk397_5_29
  · exact lpChunk397_5_30
  · exact lpChunk397_5_31
  · exact lpChunk397_5_32
  · exact lpChunk397_5_33
  · exact lpChunk397_5_34
  · exact lpChunk397_5_35
  · exact lpChunk397_5_36
  · exact lpChunk397_5_37
  · exact lpChunk397_5_38
  · exact lpChunk397_5_39
  · exact lpChunk397_5_40
  · exact lpChunk397_5_41
  · exact lpChunk397_5_42
  · exact lpChunk397_5_43
  · exact lpChunk397_5_44
  · exact lpChunk397_5_45
  · exact lpChunk397_5_46
  · exact lpChunk397_5_47
  · exact lpChunk397_5_48
  · exact lpChunk397_5_49
  · exact lpChunk397_5_50
  · exact lpChunk397_5_51
  · exact lpChunk397_5_52
  · exact lpChunk397_5_53
  · exact lpChunk397_5_54
  · exact lpChunk397_5_55
  · exact lpChunk397_5_56
  · exact lpChunk397_5_57
  · exact lpChunk397_5_58
  · exact lpChunk397_5_59
  · exact lpChunk397_5_60
  · exact lpChunk397_5_61
  · exact lpChunk397_5_62
  · exact lpChunk397_5_63
def lpNode397_5 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_5 := .leaf lpCombo397_5
  (lpPass_from_chunks tenOrbitShape397 (shapeKnown 10 tenOrbitShape397) lpAssume397_5 lpCombo397_5 (fun j => lpChunkClaim397_5[j]!)
    (by decide +kernel) lpAll397_5 (by decide +kernel))

#print axioms lpNode397_5

end UnionClosedBoundary.FiniteMask
