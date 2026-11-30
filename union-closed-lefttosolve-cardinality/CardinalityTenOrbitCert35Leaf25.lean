import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_25 : List ℤ := [0, 0, -5, 0, 0, 0, -3, 0, -2, 0, -19, 0, 0, 0, -7, 0, -6, 0, -39, 0, -4, 0, -18, 0, -22, 0, -53, 0, -10, 0, -37, 0, -3, 0, -27, 0, -2, 0, -11, 0, -17, 0, -50, 0, -7, 0, -12, 0, -31, 0, -74, 0, -17, 0, -14, 0, -65, 0, -65, 0, -25, 0, -35, -32]
private theorem lpChunk35_25_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 2 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_25_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_25_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_25_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 10 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_25_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 14 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_25_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 16 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_25_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 18 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_25_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 20 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_25_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 22 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_25_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 24 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_25_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 26 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_25_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 28 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_25_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 30 = (-37:ℤ) := by decide +kernel
private theorem lpChunk35_25_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_25_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 34 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_25_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 36 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_25_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 38 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_25_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 40 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_25_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 42 = (-50:ℤ) := by decide +kernel
private theorem lpChunk35_25_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 44 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_25_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_25_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 48 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_25_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 50 = (-74:ℤ) := by decide +kernel
private theorem lpChunk35_25_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 52 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_25_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 54 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_25_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 56 = (-65:ℤ) := by decide +kernel
private theorem lpChunk35_25_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 58 = (-65:ℤ) := by decide +kernel
private theorem lpChunk35_25_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 60 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_25_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_25_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 62 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_25_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 63 = (-32:ℤ) := by decide +kernel
private theorem lpAll35_25 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_25 j.val = lpChunkClaim35_25[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_25_0
  · exact lpChunk35_25_1
  · exact lpChunk35_25_2
  · exact lpChunk35_25_3
  · exact lpChunk35_25_4
  · exact lpChunk35_25_5
  · exact lpChunk35_25_6
  · exact lpChunk35_25_7
  · exact lpChunk35_25_8
  · exact lpChunk35_25_9
  · exact lpChunk35_25_10
  · exact lpChunk35_25_11
  · exact lpChunk35_25_12
  · exact lpChunk35_25_13
  · exact lpChunk35_25_14
  · exact lpChunk35_25_15
  · exact lpChunk35_25_16
  · exact lpChunk35_25_17
  · exact lpChunk35_25_18
  · exact lpChunk35_25_19
  · exact lpChunk35_25_20
  · exact lpChunk35_25_21
  · exact lpChunk35_25_22
  · exact lpChunk35_25_23
  · exact lpChunk35_25_24
  · exact lpChunk35_25_25
  · exact lpChunk35_25_26
  · exact lpChunk35_25_27
  · exact lpChunk35_25_28
  · exact lpChunk35_25_29
  · exact lpChunk35_25_30
  · exact lpChunk35_25_31
  · exact lpChunk35_25_32
  · exact lpChunk35_25_33
  · exact lpChunk35_25_34
  · exact lpChunk35_25_35
  · exact lpChunk35_25_36
  · exact lpChunk35_25_37
  · exact lpChunk35_25_38
  · exact lpChunk35_25_39
  · exact lpChunk35_25_40
  · exact lpChunk35_25_41
  · exact lpChunk35_25_42
  · exact lpChunk35_25_43
  · exact lpChunk35_25_44
  · exact lpChunk35_25_45
  · exact lpChunk35_25_46
  · exact lpChunk35_25_47
  · exact lpChunk35_25_48
  · exact lpChunk35_25_49
  · exact lpChunk35_25_50
  · exact lpChunk35_25_51
  · exact lpChunk35_25_52
  · exact lpChunk35_25_53
  · exact lpChunk35_25_54
  · exact lpChunk35_25_55
  · exact lpChunk35_25_56
  · exact lpChunk35_25_57
  · exact lpChunk35_25_58
  · exact lpChunk35_25_59
  · exact lpChunk35_25_60
  · exact lpChunk35_25_61
  · exact lpChunk35_25_62
  · exact lpChunk35_25_63
def lpNode35_25 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_25 := .leaf lpCombo35_25
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_25 lpCombo35_25 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_25[j]!)
    (by decide +kernel) lpAll35_25 (by decide +kernel))

#print axioms lpNode35_25

end UnionClosedBoundary.FiniteMask
