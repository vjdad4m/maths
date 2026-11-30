import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_13 : List ℤ := [-14, -11, -10, -3, -12, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -69, -50, -51, -30, -49, -28, -25, -4, 0, 0, 0, 0, 0, 0, 0, 0, -35, -19, -18, -3, -20, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -79, -55, -64, -20, -53, -20, -16, -3, -109, -54, -54, -10, -54, -10, -11, -2]
private theorem lpChunk3_13_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 0 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_13_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 1 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_13_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_13_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 3 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 4 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_13_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 5 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 16 = (-69:ℤ) := by decide +kernel
private theorem lpChunk3_13_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 17 = (-50:ℤ) := by decide +kernel
private theorem lpChunk3_13_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 18 = (-51:ℤ) := by decide +kernel
private theorem lpChunk3_13_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 19 = (-30:ℤ) := by decide +kernel
private theorem lpChunk3_13_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 20 = (-49:ℤ) := by decide +kernel
private theorem lpChunk3_13_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 21 = (-28:ℤ) := by decide +kernel
private theorem lpChunk3_13_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 22 = (-25:ℤ) := by decide +kernel
private theorem lpChunk3_13_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_13_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 32 = (-35:ℤ) := by decide +kernel
private theorem lpChunk3_13_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 33 = (-19:ℤ) := by decide +kernel
private theorem lpChunk3_13_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 34 = (-18:ℤ) := by decide +kernel
private theorem lpChunk3_13_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 36 = (-20:ℤ) := by decide +kernel
private theorem lpChunk3_13_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_13_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 48 = (-79:ℤ) := by decide +kernel
private theorem lpChunk3_13_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 49 = (-55:ℤ) := by decide +kernel
private theorem lpChunk3_13_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 50 = (-64:ℤ) := by decide +kernel
private theorem lpChunk3_13_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 51 = (-20:ℤ) := by decide +kernel
private theorem lpChunk3_13_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 52 = (-53:ℤ) := by decide +kernel
private theorem lpChunk3_13_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 53 = (-20:ℤ) := by decide +kernel
private theorem lpChunk3_13_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 54 = (-16:ℤ) := by decide +kernel
private theorem lpChunk3_13_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 55 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_13_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 56 = (-109:ℤ) := by decide +kernel
private theorem lpChunk3_13_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 57 = (-54:ℤ) := by decide +kernel
private theorem lpChunk3_13_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 58 = (-54:ℤ) := by decide +kernel
private theorem lpChunk3_13_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 59 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_13_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 60 = (-54:ℤ) := by decide +kernel
private theorem lpChunk3_13_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 61 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_13_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_13_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 63 = (-2:ℤ) := by decide +kernel
private theorem lpAll3_13 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_13 j.val = lpChunkClaim3_13[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_13_0
  · exact lpChunk3_13_1
  · exact lpChunk3_13_2
  · exact lpChunk3_13_3
  · exact lpChunk3_13_4
  · exact lpChunk3_13_5
  · exact lpChunk3_13_6
  · exact lpChunk3_13_7
  · exact lpChunk3_13_8
  · exact lpChunk3_13_9
  · exact lpChunk3_13_10
  · exact lpChunk3_13_11
  · exact lpChunk3_13_12
  · exact lpChunk3_13_13
  · exact lpChunk3_13_14
  · exact lpChunk3_13_15
  · exact lpChunk3_13_16
  · exact lpChunk3_13_17
  · exact lpChunk3_13_18
  · exact lpChunk3_13_19
  · exact lpChunk3_13_20
  · exact lpChunk3_13_21
  · exact lpChunk3_13_22
  · exact lpChunk3_13_23
  · exact lpChunk3_13_24
  · exact lpChunk3_13_25
  · exact lpChunk3_13_26
  · exact lpChunk3_13_27
  · exact lpChunk3_13_28
  · exact lpChunk3_13_29
  · exact lpChunk3_13_30
  · exact lpChunk3_13_31
  · exact lpChunk3_13_32
  · exact lpChunk3_13_33
  · exact lpChunk3_13_34
  · exact lpChunk3_13_35
  · exact lpChunk3_13_36
  · exact lpChunk3_13_37
  · exact lpChunk3_13_38
  · exact lpChunk3_13_39
  · exact lpChunk3_13_40
  · exact lpChunk3_13_41
  · exact lpChunk3_13_42
  · exact lpChunk3_13_43
  · exact lpChunk3_13_44
  · exact lpChunk3_13_45
  · exact lpChunk3_13_46
  · exact lpChunk3_13_47
  · exact lpChunk3_13_48
  · exact lpChunk3_13_49
  · exact lpChunk3_13_50
  · exact lpChunk3_13_51
  · exact lpChunk3_13_52
  · exact lpChunk3_13_53
  · exact lpChunk3_13_54
  · exact lpChunk3_13_55
  · exact lpChunk3_13_56
  · exact lpChunk3_13_57
  · exact lpChunk3_13_58
  · exact lpChunk3_13_59
  · exact lpChunk3_13_60
  · exact lpChunk3_13_61
  · exact lpChunk3_13_62
  · exact lpChunk3_13_63
def lpNode3_13 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_13 := .leaf lpCombo3_13
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_13 lpCombo3_13 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_13[j]!)
    (by decide +kernel) lpAll3_13 (by decide +kernel))

#print axioms lpNode3_13

end UnionClosedBoundary.FiniteMask
