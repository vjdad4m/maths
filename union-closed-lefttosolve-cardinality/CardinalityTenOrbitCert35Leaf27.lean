import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_27 : List ℤ := [0, 0, -14, 0, 0, 0, -2, 0, -4, 0, -32, 0, 0, 0, -5, 0, -1, 0, -15, 0, 0, 0, 0, 0, -3, 0, -19, 0, 0, 0, 0, 0, -24, 0, -66, 0, -8, 0, -17, 0, -48, 0, -69, 0, -13, 0, -9, 0, -27, 0, -91, 0, -4, 0, -26, 0, -37, 0, -96, 0, -2, 0, -24, -14]
private theorem lpChunk35_27_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 2 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_27_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_27_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 8 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_27_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 10 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_27_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_27_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_27_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 18 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_27_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_27_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 26 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_27_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 32 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_27_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 34 = (-66:ℤ) := by decide +kernel
private theorem lpChunk35_27_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_27_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 38 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_27_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 40 = (-48:ℤ) := by decide +kernel
private theorem lpChunk35_27_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 42 = (-69:ℤ) := by decide +kernel
private theorem lpChunk35_27_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 44 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_27_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 46 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_27_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 48 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_27_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 50 = (-91:ℤ) := by decide +kernel
private theorem lpChunk35_27_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_27_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 54 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_27_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 56 = (-37:ℤ) := by decide +kernel
private theorem lpChunk35_27_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 58 = (-96:ℤ) := by decide +kernel
private theorem lpChunk35_27_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_27_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_27_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 62 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_27_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 63 = (-14:ℤ) := by decide +kernel
private theorem lpAll35_27 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_27 j.val = lpChunkClaim35_27[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_27_0
  · exact lpChunk35_27_1
  · exact lpChunk35_27_2
  · exact lpChunk35_27_3
  · exact lpChunk35_27_4
  · exact lpChunk35_27_5
  · exact lpChunk35_27_6
  · exact lpChunk35_27_7
  · exact lpChunk35_27_8
  · exact lpChunk35_27_9
  · exact lpChunk35_27_10
  · exact lpChunk35_27_11
  · exact lpChunk35_27_12
  · exact lpChunk35_27_13
  · exact lpChunk35_27_14
  · exact lpChunk35_27_15
  · exact lpChunk35_27_16
  · exact lpChunk35_27_17
  · exact lpChunk35_27_18
  · exact lpChunk35_27_19
  · exact lpChunk35_27_20
  · exact lpChunk35_27_21
  · exact lpChunk35_27_22
  · exact lpChunk35_27_23
  · exact lpChunk35_27_24
  · exact lpChunk35_27_25
  · exact lpChunk35_27_26
  · exact lpChunk35_27_27
  · exact lpChunk35_27_28
  · exact lpChunk35_27_29
  · exact lpChunk35_27_30
  · exact lpChunk35_27_31
  · exact lpChunk35_27_32
  · exact lpChunk35_27_33
  · exact lpChunk35_27_34
  · exact lpChunk35_27_35
  · exact lpChunk35_27_36
  · exact lpChunk35_27_37
  · exact lpChunk35_27_38
  · exact lpChunk35_27_39
  · exact lpChunk35_27_40
  · exact lpChunk35_27_41
  · exact lpChunk35_27_42
  · exact lpChunk35_27_43
  · exact lpChunk35_27_44
  · exact lpChunk35_27_45
  · exact lpChunk35_27_46
  · exact lpChunk35_27_47
  · exact lpChunk35_27_48
  · exact lpChunk35_27_49
  · exact lpChunk35_27_50
  · exact lpChunk35_27_51
  · exact lpChunk35_27_52
  · exact lpChunk35_27_53
  · exact lpChunk35_27_54
  · exact lpChunk35_27_55
  · exact lpChunk35_27_56
  · exact lpChunk35_27_57
  · exact lpChunk35_27_58
  · exact lpChunk35_27_59
  · exact lpChunk35_27_60
  · exact lpChunk35_27_61
  · exact lpChunk35_27_62
  · exact lpChunk35_27_63
def lpNode35_27 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_27 := .leaf lpCombo35_27
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_27 lpCombo35_27 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_27[j]!)
    (by decide +kernel) lpAll35_27 (by decide +kernel))

#print axioms lpNode35_27

end UnionClosedBoundary.FiniteMask
