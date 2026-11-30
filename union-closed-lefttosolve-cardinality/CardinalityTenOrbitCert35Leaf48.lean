import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_48 : List ℤ := [-11, 0, -45, 0, -29, 0, -73, 0, -11, 0, -22, 0, -16, 0, -27, 0, -32, 0, -80, 0, -53, 0, -103, 0, -22, 0, -32, 0, -18, 0, -26, 0, -5, 0, -21, 0, -11, 0, -17, 0, 0, 0, -8, 0, -2, 0, -10, 0, -13, 0, -19, 0, -15, 0, -14, 0, -3, 0, -13, 0, -4, 0, -10, 0]
private theorem lpChunk35_48_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 0 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_48_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 2 = (-45:ℤ) := by decide +kernel
private theorem lpChunk35_48_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 4 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_48_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 6 = (-73:ℤ) := by decide +kernel
private theorem lpChunk35_48_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 8 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_48_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 10 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_48_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 12 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_48_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 14 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_48_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 16 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_48_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 18 = (-80:ℤ) := by decide +kernel
private theorem lpChunk35_48_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 20 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_48_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 22 = (-103:ℤ) := by decide +kernel
private theorem lpChunk35_48_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 24 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_48_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 26 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_48_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 28 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_48_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 30 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_48_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_48_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 34 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_48_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 36 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_48_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 38 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_48_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 42 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_48_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_48_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 46 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_48_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_48_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 50 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_48_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 52 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_48_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 54 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_48_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_48_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 58 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_48_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_48_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_48_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 62 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_48_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_48 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_48 j.val = lpChunkClaim35_48[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_48_0
  · exact lpChunk35_48_1
  · exact lpChunk35_48_2
  · exact lpChunk35_48_3
  · exact lpChunk35_48_4
  · exact lpChunk35_48_5
  · exact lpChunk35_48_6
  · exact lpChunk35_48_7
  · exact lpChunk35_48_8
  · exact lpChunk35_48_9
  · exact lpChunk35_48_10
  · exact lpChunk35_48_11
  · exact lpChunk35_48_12
  · exact lpChunk35_48_13
  · exact lpChunk35_48_14
  · exact lpChunk35_48_15
  · exact lpChunk35_48_16
  · exact lpChunk35_48_17
  · exact lpChunk35_48_18
  · exact lpChunk35_48_19
  · exact lpChunk35_48_20
  · exact lpChunk35_48_21
  · exact lpChunk35_48_22
  · exact lpChunk35_48_23
  · exact lpChunk35_48_24
  · exact lpChunk35_48_25
  · exact lpChunk35_48_26
  · exact lpChunk35_48_27
  · exact lpChunk35_48_28
  · exact lpChunk35_48_29
  · exact lpChunk35_48_30
  · exact lpChunk35_48_31
  · exact lpChunk35_48_32
  · exact lpChunk35_48_33
  · exact lpChunk35_48_34
  · exact lpChunk35_48_35
  · exact lpChunk35_48_36
  · exact lpChunk35_48_37
  · exact lpChunk35_48_38
  · exact lpChunk35_48_39
  · exact lpChunk35_48_40
  · exact lpChunk35_48_41
  · exact lpChunk35_48_42
  · exact lpChunk35_48_43
  · exact lpChunk35_48_44
  · exact lpChunk35_48_45
  · exact lpChunk35_48_46
  · exact lpChunk35_48_47
  · exact lpChunk35_48_48
  · exact lpChunk35_48_49
  · exact lpChunk35_48_50
  · exact lpChunk35_48_51
  · exact lpChunk35_48_52
  · exact lpChunk35_48_53
  · exact lpChunk35_48_54
  · exact lpChunk35_48_55
  · exact lpChunk35_48_56
  · exact lpChunk35_48_57
  · exact lpChunk35_48_58
  · exact lpChunk35_48_59
  · exact lpChunk35_48_60
  · exact lpChunk35_48_61
  · exact lpChunk35_48_62
  · exact lpChunk35_48_63
def lpNode35_48 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_48 := .leaf lpCombo35_48
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_48 lpCombo35_48 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_48[j]!)
    (by decide +kernel) lpAll35_48 (by decide +kernel))

#print axioms lpNode35_48

end UnionClosedBoundary.FiniteMask
