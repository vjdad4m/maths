import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_60 : List ℤ := [-25, 0, -35, 0, -47, 0, -43, 0, -29, 0, -12, 0, -27, 0, -2, 0, -52, 0, -27, 0, -63, 0, -23, 0, -24, 0, -11, 0, -17, 0, -4, 0, -24, 0, -8, 0, -20, 0, -4, 0, -4, 0, 0, 0, -1, 0, 0, 0, -27, 0, -4, 0, -15, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk35_60_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 0 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_60_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 2 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_60_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 4 = (-47:ℤ) := by decide +kernel
private theorem lpChunk35_60_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 6 = (-43:ℤ) := by decide +kernel
private theorem lpChunk35_60_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 8 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_60_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_60_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 12 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_60_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_60_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 16 = (-52:ℤ) := by decide +kernel
private theorem lpChunk35_60_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 18 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_60_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 20 = (-63:ℤ) := by decide +kernel
private theorem lpChunk35_60_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 22 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_60_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 24 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_60_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 26 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_60_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 28 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_60_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_60_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 32 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_60_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_60_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 36 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_60_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_60_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_60_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_60_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 48 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_60_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_60_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 52 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_60_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_60_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_60_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_60_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_60 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_60 j.val = lpChunkClaim35_60[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_60_0
  · exact lpChunk35_60_1
  · exact lpChunk35_60_2
  · exact lpChunk35_60_3
  · exact lpChunk35_60_4
  · exact lpChunk35_60_5
  · exact lpChunk35_60_6
  · exact lpChunk35_60_7
  · exact lpChunk35_60_8
  · exact lpChunk35_60_9
  · exact lpChunk35_60_10
  · exact lpChunk35_60_11
  · exact lpChunk35_60_12
  · exact lpChunk35_60_13
  · exact lpChunk35_60_14
  · exact lpChunk35_60_15
  · exact lpChunk35_60_16
  · exact lpChunk35_60_17
  · exact lpChunk35_60_18
  · exact lpChunk35_60_19
  · exact lpChunk35_60_20
  · exact lpChunk35_60_21
  · exact lpChunk35_60_22
  · exact lpChunk35_60_23
  · exact lpChunk35_60_24
  · exact lpChunk35_60_25
  · exact lpChunk35_60_26
  · exact lpChunk35_60_27
  · exact lpChunk35_60_28
  · exact lpChunk35_60_29
  · exact lpChunk35_60_30
  · exact lpChunk35_60_31
  · exact lpChunk35_60_32
  · exact lpChunk35_60_33
  · exact lpChunk35_60_34
  · exact lpChunk35_60_35
  · exact lpChunk35_60_36
  · exact lpChunk35_60_37
  · exact lpChunk35_60_38
  · exact lpChunk35_60_39
  · exact lpChunk35_60_40
  · exact lpChunk35_60_41
  · exact lpChunk35_60_42
  · exact lpChunk35_60_43
  · exact lpChunk35_60_44
  · exact lpChunk35_60_45
  · exact lpChunk35_60_46
  · exact lpChunk35_60_47
  · exact lpChunk35_60_48
  · exact lpChunk35_60_49
  · exact lpChunk35_60_50
  · exact lpChunk35_60_51
  · exact lpChunk35_60_52
  · exact lpChunk35_60_53
  · exact lpChunk35_60_54
  · exact lpChunk35_60_55
  · exact lpChunk35_60_56
  · exact lpChunk35_60_57
  · exact lpChunk35_60_58
  · exact lpChunk35_60_59
  · exact lpChunk35_60_60
  · exact lpChunk35_60_61
  · exact lpChunk35_60_62
  · exact lpChunk35_60_63
def lpNode35_60 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_60 := .leaf lpCombo35_60
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_60 lpCombo35_60 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_60[j]!)
    (by decide +kernel) lpAll35_60 (by decide +kernel))

#print axioms lpNode35_60

end UnionClosedBoundary.FiniteMask
