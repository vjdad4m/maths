import CardinalityTenOrbitCert397Data
import CardinalityTenOrbitCert397Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim397_6 : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -9, -12, 0, 0, -6, -5, 0, 0, -8, -5, 0, 0, -1, 0, 0, 0, -9, -12, 0, 0, -7, -4, 0, 0, -7, -4, 0, 0, -1, 0, 0, 0, -51, -50, 0, 0, -27, -19, 0, 0, -27, -19, 0, 0, -3, 0, 0, 0]
private theorem lpChunk397_6_0 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_6_1 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_2 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_3 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_4 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_5 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_6 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_7 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_8 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_9 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_10 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_11 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_12 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 12 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_6_13 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_14 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_15 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_16 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 16 = (-9:ℤ) := by decide +kernel
private theorem lpChunk397_6_17 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 17 = (-12:ℤ) := by decide +kernel
private theorem lpChunk397_6_18 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_19 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_20 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk397_6_21 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 21 = (-5:ℤ) := by decide +kernel
private theorem lpChunk397_6_22 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_23 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_24 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 24 = (-8:ℤ) := by decide +kernel
private theorem lpChunk397_6_25 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 25 = (-5:ℤ) := by decide +kernel
private theorem lpChunk397_6_26 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_27 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_28 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_6_29 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_30 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_31 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_32 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 32 = (-9:ℤ) := by decide +kernel
private theorem lpChunk397_6_33 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 33 = (-12:ℤ) := by decide +kernel
private theorem lpChunk397_6_34 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_35 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_36 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 36 = (-7:ℤ) := by decide +kernel
private theorem lpChunk397_6_37 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_6_38 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_39 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_40 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 40 = (-7:ℤ) := by decide +kernel
private theorem lpChunk397_6_41 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 41 = (-4:ℤ) := by decide +kernel
private theorem lpChunk397_6_42 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_43 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_44 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk397_6_45 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_46 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_47 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_48 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 48 = (-51:ℤ) := by decide +kernel
private theorem lpChunk397_6_49 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 49 = (-50:ℤ) := by decide +kernel
private theorem lpChunk397_6_50 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_51 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_52 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 52 = (-27:ℤ) := by decide +kernel
private theorem lpChunk397_6_53 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 53 = (-19:ℤ) := by decide +kernel
private theorem lpChunk397_6_54 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_55 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_56 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 56 = (-27:ℤ) := by decide +kernel
private theorem lpChunk397_6_57 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 57 = (-19:ℤ) := by decide +kernel
private theorem lpChunk397_6_58 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_59 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_60 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk397_6_61 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_62 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk397_6_63 : lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll397_6 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask397 lpCombo397_6 j.val = lpChunkClaim397_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk397_6_0
  · exact lpChunk397_6_1
  · exact lpChunk397_6_2
  · exact lpChunk397_6_3
  · exact lpChunk397_6_4
  · exact lpChunk397_6_5
  · exact lpChunk397_6_6
  · exact lpChunk397_6_7
  · exact lpChunk397_6_8
  · exact lpChunk397_6_9
  · exact lpChunk397_6_10
  · exact lpChunk397_6_11
  · exact lpChunk397_6_12
  · exact lpChunk397_6_13
  · exact lpChunk397_6_14
  · exact lpChunk397_6_15
  · exact lpChunk397_6_16
  · exact lpChunk397_6_17
  · exact lpChunk397_6_18
  · exact lpChunk397_6_19
  · exact lpChunk397_6_20
  · exact lpChunk397_6_21
  · exact lpChunk397_6_22
  · exact lpChunk397_6_23
  · exact lpChunk397_6_24
  · exact lpChunk397_6_25
  · exact lpChunk397_6_26
  · exact lpChunk397_6_27
  · exact lpChunk397_6_28
  · exact lpChunk397_6_29
  · exact lpChunk397_6_30
  · exact lpChunk397_6_31
  · exact lpChunk397_6_32
  · exact lpChunk397_6_33
  · exact lpChunk397_6_34
  · exact lpChunk397_6_35
  · exact lpChunk397_6_36
  · exact lpChunk397_6_37
  · exact lpChunk397_6_38
  · exact lpChunk397_6_39
  · exact lpChunk397_6_40
  · exact lpChunk397_6_41
  · exact lpChunk397_6_42
  · exact lpChunk397_6_43
  · exact lpChunk397_6_44
  · exact lpChunk397_6_45
  · exact lpChunk397_6_46
  · exact lpChunk397_6_47
  · exact lpChunk397_6_48
  · exact lpChunk397_6_49
  · exact lpChunk397_6_50
  · exact lpChunk397_6_51
  · exact lpChunk397_6_52
  · exact lpChunk397_6_53
  · exact lpChunk397_6_54
  · exact lpChunk397_6_55
  · exact lpChunk397_6_56
  · exact lpChunk397_6_57
  · exact lpChunk397_6_58
  · exact lpChunk397_6_59
  · exact lpChunk397_6_60
  · exact lpChunk397_6_61
  · exact lpChunk397_6_62
  · exact lpChunk397_6_63
def lpNode397_6 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_6 := .leaf lpCombo397_6
  (lpPass_from_cached_chunks tenOrbitShape397 (shapeKnown 10 tenOrbitShape397) lpAssume397_6 lpCombo397_6 tenOrbitSlotMask397 tenOrbitSlotMask397_checked (fun j => lpChunkClaim397_6[j]!)
    (by decide +kernel) lpAll397_6 (by decide +kernel))

#print axioms lpNode397_6

end UnionClosedBoundary.FiniteMask
