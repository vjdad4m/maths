import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_12 : List ℤ := [-19, -74, 0, 0, -19, -45, 0, 0, -20, -43, 0, 0, -8, -26, 0, 0, -22, -75, 0, 0, -7, -29, 0, 0, -10, -30, 0, 0, 0, -3, 0, 0, -22, -70, 0, 0, -7, -35, 0, 0, -7, -29, 0, 0, -2, -3, 0, 0, -13, -38, 0, 0, -2, -5, 0, 0, -2, -5, 0, 0, 0, 0, 0, 0]
private theorem lpChunk17_12_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 0 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_12_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 1 = (-74:ℤ) := by decide +kernel
private theorem lpChunk17_12_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 4 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_12_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 5 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_12_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_12_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 9 = (-43:ℤ) := by decide +kernel
private theorem lpChunk17_12_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_12_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 13 = (-26:ℤ) := by decide +kernel
private theorem lpChunk17_12_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 16 = (-22:ℤ) := by decide +kernel
private theorem lpChunk17_12_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 17 = (-75:ℤ) := by decide +kernel
private theorem lpChunk17_12_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 20 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_12_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 21 = (-29:ℤ) := by decide +kernel
private theorem lpChunk17_12_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 24 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_12_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 25 = (-30:ℤ) := by decide +kernel
private theorem lpChunk17_12_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 29 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_12_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 32 = (-22:ℤ) := by decide +kernel
private theorem lpChunk17_12_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 33 = (-70:ℤ) := by decide +kernel
private theorem lpChunk17_12_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 36 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_12_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 37 = (-35:ℤ) := by decide +kernel
private theorem lpChunk17_12_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 40 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_12_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 41 = (-29:ℤ) := by decide +kernel
private theorem lpChunk17_12_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_12_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 45 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_12_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_12_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 49 = (-38:ℤ) := by decide +kernel
private theorem lpChunk17_12_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_12_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_12_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_12_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 57 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_12_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_12_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 63 = (0:ℤ) := by decide +kernel
private theorem lpAll17_12 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_12 j.val = lpChunkClaim17_12[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_12_0
  · exact lpChunk17_12_1
  · exact lpChunk17_12_2
  · exact lpChunk17_12_3
  · exact lpChunk17_12_4
  · exact lpChunk17_12_5
  · exact lpChunk17_12_6
  · exact lpChunk17_12_7
  · exact lpChunk17_12_8
  · exact lpChunk17_12_9
  · exact lpChunk17_12_10
  · exact lpChunk17_12_11
  · exact lpChunk17_12_12
  · exact lpChunk17_12_13
  · exact lpChunk17_12_14
  · exact lpChunk17_12_15
  · exact lpChunk17_12_16
  · exact lpChunk17_12_17
  · exact lpChunk17_12_18
  · exact lpChunk17_12_19
  · exact lpChunk17_12_20
  · exact lpChunk17_12_21
  · exact lpChunk17_12_22
  · exact lpChunk17_12_23
  · exact lpChunk17_12_24
  · exact lpChunk17_12_25
  · exact lpChunk17_12_26
  · exact lpChunk17_12_27
  · exact lpChunk17_12_28
  · exact lpChunk17_12_29
  · exact lpChunk17_12_30
  · exact lpChunk17_12_31
  · exact lpChunk17_12_32
  · exact lpChunk17_12_33
  · exact lpChunk17_12_34
  · exact lpChunk17_12_35
  · exact lpChunk17_12_36
  · exact lpChunk17_12_37
  · exact lpChunk17_12_38
  · exact lpChunk17_12_39
  · exact lpChunk17_12_40
  · exact lpChunk17_12_41
  · exact lpChunk17_12_42
  · exact lpChunk17_12_43
  · exact lpChunk17_12_44
  · exact lpChunk17_12_45
  · exact lpChunk17_12_46
  · exact lpChunk17_12_47
  · exact lpChunk17_12_48
  · exact lpChunk17_12_49
  · exact lpChunk17_12_50
  · exact lpChunk17_12_51
  · exact lpChunk17_12_52
  · exact lpChunk17_12_53
  · exact lpChunk17_12_54
  · exact lpChunk17_12_55
  · exact lpChunk17_12_56
  · exact lpChunk17_12_57
  · exact lpChunk17_12_58
  · exact lpChunk17_12_59
  · exact lpChunk17_12_60
  · exact lpChunk17_12_61
  · exact lpChunk17_12_62
  · exact lpChunk17_12_63
def lpNode17_12 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_12 := .leaf lpCombo17_12
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_12 lpCombo17_12 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_12[j]!)
    (by decide +kernel) lpAll17_12 (by decide +kernel))

#print axioms lpNode17_12

end UnionClosedBoundary.FiniteMask
