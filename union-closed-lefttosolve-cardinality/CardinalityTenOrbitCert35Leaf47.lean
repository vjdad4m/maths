import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_47 : List ℤ := [0, 0, 0, 0, -13, 0, -13, 0, -2, 0, -1, 0, -25, 0, -15, 0, -1, 0, -1, 0, -26, 0, -20, 0, -3, 0, -1, 0, -35, 0, -24, 0, -5, 0, -3, 0, -41, 0, -34, 0, -10, 0, -5, 0, -53, 0, -38, 0, -10, 0, -7, 0, -58, 0, -42, 0, -15, 0, -1, 0, -37, 0, -13, -32]
private theorem lpChunk35_47_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_47_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 6 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_47_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_47_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_47_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 12 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_47_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 14 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_47_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_47_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_47_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 20 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_47_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 22 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_47_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 24 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_47_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_47_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 28 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_47_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 30 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_47_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_47_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_47_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 36 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_47_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 38 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_47_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 40 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_47_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_47_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 44 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_47_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 46 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_47_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 48 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_47_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 50 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_47_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 52 = (-58:ℤ) := by decide +kernel
private theorem lpChunk35_47_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 54 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_47_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 56 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_47_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_47_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 60 = (-37:ℤ) := by decide +kernel
private theorem lpChunk35_47_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_47_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 62 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_47_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 63 = (-32:ℤ) := by decide +kernel
private theorem lpAll35_47 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_47 j.val = lpChunkClaim35_47[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_47_0
  · exact lpChunk35_47_1
  · exact lpChunk35_47_2
  · exact lpChunk35_47_3
  · exact lpChunk35_47_4
  · exact lpChunk35_47_5
  · exact lpChunk35_47_6
  · exact lpChunk35_47_7
  · exact lpChunk35_47_8
  · exact lpChunk35_47_9
  · exact lpChunk35_47_10
  · exact lpChunk35_47_11
  · exact lpChunk35_47_12
  · exact lpChunk35_47_13
  · exact lpChunk35_47_14
  · exact lpChunk35_47_15
  · exact lpChunk35_47_16
  · exact lpChunk35_47_17
  · exact lpChunk35_47_18
  · exact lpChunk35_47_19
  · exact lpChunk35_47_20
  · exact lpChunk35_47_21
  · exact lpChunk35_47_22
  · exact lpChunk35_47_23
  · exact lpChunk35_47_24
  · exact lpChunk35_47_25
  · exact lpChunk35_47_26
  · exact lpChunk35_47_27
  · exact lpChunk35_47_28
  · exact lpChunk35_47_29
  · exact lpChunk35_47_30
  · exact lpChunk35_47_31
  · exact lpChunk35_47_32
  · exact lpChunk35_47_33
  · exact lpChunk35_47_34
  · exact lpChunk35_47_35
  · exact lpChunk35_47_36
  · exact lpChunk35_47_37
  · exact lpChunk35_47_38
  · exact lpChunk35_47_39
  · exact lpChunk35_47_40
  · exact lpChunk35_47_41
  · exact lpChunk35_47_42
  · exact lpChunk35_47_43
  · exact lpChunk35_47_44
  · exact lpChunk35_47_45
  · exact lpChunk35_47_46
  · exact lpChunk35_47_47
  · exact lpChunk35_47_48
  · exact lpChunk35_47_49
  · exact lpChunk35_47_50
  · exact lpChunk35_47_51
  · exact lpChunk35_47_52
  · exact lpChunk35_47_53
  · exact lpChunk35_47_54
  · exact lpChunk35_47_55
  · exact lpChunk35_47_56
  · exact lpChunk35_47_57
  · exact lpChunk35_47_58
  · exact lpChunk35_47_59
  · exact lpChunk35_47_60
  · exact lpChunk35_47_61
  · exact lpChunk35_47_62
  · exact lpChunk35_47_63
def lpNode35_47 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_47 := .leaf lpCombo35_47
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_47 lpCombo35_47 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_47[j]!)
    (by decide +kernel) lpAll35_47 (by decide +kernel))

#print axioms lpNode35_47

end UnionClosedBoundary.FiniteMask
