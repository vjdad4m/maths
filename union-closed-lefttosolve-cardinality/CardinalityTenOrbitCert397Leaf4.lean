import CardinalityTenOrbitCert397Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim397_4 : List ℤ := [0, -2, 0, 0, -7, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, -10, 0, 0, -19, -13, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -4, -3, 0, 0, -9, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk397_4_0 : lpChunkValue tenOrbitShape397 lpCombo397_4 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_1 : lpChunkValue tenOrbitShape397 lpCombo397_4 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_4_2 : lpChunkValue tenOrbitShape397 lpCombo397_4 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_3 : lpChunkValue tenOrbitShape397 lpCombo397_4 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_4 : lpChunkValue tenOrbitShape397 lpCombo397_4 4 = (-7:ℤ) := by decide +kernel
private theorem lpChunk397_4_5 : lpChunkValue tenOrbitShape397 lpCombo397_4 5 = (-12:ℤ) := by decide +kernel
private theorem lpChunk397_4_6 : lpChunkValue tenOrbitShape397 lpCombo397_4 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_7 : lpChunkValue tenOrbitShape397 lpCombo397_4 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_8 : lpChunkValue tenOrbitShape397 lpCombo397_4 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_9 : lpChunkValue tenOrbitShape397 lpCombo397_4 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_10 : lpChunkValue tenOrbitShape397 lpCombo397_4 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_11 : lpChunkValue tenOrbitShape397 lpCombo397_4 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_12 : lpChunkValue tenOrbitShape397 lpCombo397_4 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_13 : lpChunkValue tenOrbitShape397 lpCombo397_4 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_14 : lpChunkValue tenOrbitShape397 lpCombo397_4 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_15 : lpChunkValue tenOrbitShape397 lpCombo397_4 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_16 : lpChunkValue tenOrbitShape397 lpCombo397_4 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_17 : lpChunkValue tenOrbitShape397 lpCombo397_4 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_18 : lpChunkValue tenOrbitShape397 lpCombo397_4 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_19 : lpChunkValue tenOrbitShape397 lpCombo397_4 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_20 : lpChunkValue tenOrbitShape397 lpCombo397_4 20 = (-7:ℤ) := by decide +kernel
private theorem lpChunk397_4_21 : lpChunkValue tenOrbitShape397 lpCombo397_4 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk397_4_22 : lpChunkValue tenOrbitShape397 lpCombo397_4 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_23 : lpChunkValue tenOrbitShape397 lpCombo397_4 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_24 : lpChunkValue tenOrbitShape397 lpCombo397_4 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_25 : lpChunkValue tenOrbitShape397 lpCombo397_4 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_26 : lpChunkValue tenOrbitShape397 lpCombo397_4 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_27 : lpChunkValue tenOrbitShape397 lpCombo397_4 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_28 : lpChunkValue tenOrbitShape397 lpCombo397_4 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_29 : lpChunkValue tenOrbitShape397 lpCombo397_4 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_30 : lpChunkValue tenOrbitShape397 lpCombo397_4 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_31 : lpChunkValue tenOrbitShape397 lpCombo397_4 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_32 : lpChunkValue tenOrbitShape397 lpCombo397_4 32 = (-7:ℤ) := by decide +kernel
private theorem lpChunk397_4_33 : lpChunkValue tenOrbitShape397 lpCombo397_4 33 = (-10:ℤ) := by decide +kernel
private theorem lpChunk397_4_34 : lpChunkValue tenOrbitShape397 lpCombo397_4 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_35 : lpChunkValue tenOrbitShape397 lpCombo397_4 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_36 : lpChunkValue tenOrbitShape397 lpCombo397_4 36 = (-19:ℤ) := by decide +kernel
private theorem lpChunk397_4_37 : lpChunkValue tenOrbitShape397 lpCombo397_4 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk397_4_38 : lpChunkValue tenOrbitShape397 lpCombo397_4 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_39 : lpChunkValue tenOrbitShape397 lpCombo397_4 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_40 : lpChunkValue tenOrbitShape397 lpCombo397_4 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_41 : lpChunkValue tenOrbitShape397 lpCombo397_4 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_42 : lpChunkValue tenOrbitShape397 lpCombo397_4 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_43 : lpChunkValue tenOrbitShape397 lpCombo397_4 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_44 : lpChunkValue tenOrbitShape397 lpCombo397_4 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_4_45 : lpChunkValue tenOrbitShape397 lpCombo397_4 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_46 : lpChunkValue tenOrbitShape397 lpCombo397_4 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_47 : lpChunkValue tenOrbitShape397 lpCombo397_4 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_48 : lpChunkValue tenOrbitShape397 lpCombo397_4 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_4_49 : lpChunkValue tenOrbitShape397 lpCombo397_4 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk397_4_50 : lpChunkValue tenOrbitShape397 lpCombo397_4 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_51 : lpChunkValue tenOrbitShape397 lpCombo397_4 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_52 : lpChunkValue tenOrbitShape397 lpCombo397_4 52 = (-9:ℤ) := by decide +kernel
private theorem lpChunk397_4_53 : lpChunkValue tenOrbitShape397 lpCombo397_4 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk397_4_54 : lpChunkValue tenOrbitShape397 lpCombo397_4 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_55 : lpChunkValue tenOrbitShape397 lpCombo397_4 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_56 : lpChunkValue tenOrbitShape397 lpCombo397_4 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_57 : lpChunkValue tenOrbitShape397 lpCombo397_4 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_58 : lpChunkValue tenOrbitShape397 lpCombo397_4 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_59 : lpChunkValue tenOrbitShape397 lpCombo397_4 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_60 : lpChunkValue tenOrbitShape397 lpCombo397_4 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_61 : lpChunkValue tenOrbitShape397 lpCombo397_4 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_62 : lpChunkValue tenOrbitShape397 lpCombo397_4 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_4_63 : lpChunkValue tenOrbitShape397 lpCombo397_4 63 = (0:ℤ) := by decide +kernel
private theorem lpAll397_4 : ∀ j : Fin 64, lpChunkValue tenOrbitShape397 lpCombo397_4 j.val = lpChunkClaim397_4[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk397_4_0
  · exact lpChunk397_4_1
  · exact lpChunk397_4_2
  · exact lpChunk397_4_3
  · exact lpChunk397_4_4
  · exact lpChunk397_4_5
  · exact lpChunk397_4_6
  · exact lpChunk397_4_7
  · exact lpChunk397_4_8
  · exact lpChunk397_4_9
  · exact lpChunk397_4_10
  · exact lpChunk397_4_11
  · exact lpChunk397_4_12
  · exact lpChunk397_4_13
  · exact lpChunk397_4_14
  · exact lpChunk397_4_15
  · exact lpChunk397_4_16
  · exact lpChunk397_4_17
  · exact lpChunk397_4_18
  · exact lpChunk397_4_19
  · exact lpChunk397_4_20
  · exact lpChunk397_4_21
  · exact lpChunk397_4_22
  · exact lpChunk397_4_23
  · exact lpChunk397_4_24
  · exact lpChunk397_4_25
  · exact lpChunk397_4_26
  · exact lpChunk397_4_27
  · exact lpChunk397_4_28
  · exact lpChunk397_4_29
  · exact lpChunk397_4_30
  · exact lpChunk397_4_31
  · exact lpChunk397_4_32
  · exact lpChunk397_4_33
  · exact lpChunk397_4_34
  · exact lpChunk397_4_35
  · exact lpChunk397_4_36
  · exact lpChunk397_4_37
  · exact lpChunk397_4_38
  · exact lpChunk397_4_39
  · exact lpChunk397_4_40
  · exact lpChunk397_4_41
  · exact lpChunk397_4_42
  · exact lpChunk397_4_43
  · exact lpChunk397_4_44
  · exact lpChunk397_4_45
  · exact lpChunk397_4_46
  · exact lpChunk397_4_47
  · exact lpChunk397_4_48
  · exact lpChunk397_4_49
  · exact lpChunk397_4_50
  · exact lpChunk397_4_51
  · exact lpChunk397_4_52
  · exact lpChunk397_4_53
  · exact lpChunk397_4_54
  · exact lpChunk397_4_55
  · exact lpChunk397_4_56
  · exact lpChunk397_4_57
  · exact lpChunk397_4_58
  · exact lpChunk397_4_59
  · exact lpChunk397_4_60
  · exact lpChunk397_4_61
  · exact lpChunk397_4_62
  · exact lpChunk397_4_63
def lpNode397_4 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_4 := .leaf lpCombo397_4
  (lpPass_from_chunks tenOrbitShape397 (shapeKnown 10 tenOrbitShape397) lpAssume397_4 lpCombo397_4 (fun j => lpChunkClaim397_4[j]!)
    (by decide +kernel) lpAll397_4 (by decide +kernel))

#print axioms lpNode397_4

end UnionClosedBoundary.FiniteMask
