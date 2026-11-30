import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_37 : List ℤ := [-30, 0, -23, 0, -20, 0, -4, 0, -104, 0, -77, 0, -65, 0, -17, 0, -30, 0, -8, 0, -8, 0, 0, 0, -98, 0, -29, 0, -29, 0, 0, 0, -30, 0, -8, 0, -8, 0, 0, 0, -99, 0, -29, 0, -29, 0, 0, 0, -16, 0, 0, 0, -1, 0, 0, 0, -59, 0, -5, 0, -3, 0, 0, 0]
private theorem lpChunk35_37_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 0 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_37_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 2 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_37_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 4 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_37_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 6 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_37_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 8 = (-104:ℤ) := by decide +kernel
private theorem lpChunk35_37_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 10 = (-77:ℤ) := by decide +kernel
private theorem lpChunk35_37_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 12 = (-65:ℤ) := by decide +kernel
private theorem lpChunk35_37_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 14 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_37_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 16 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_37_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 18 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_37_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 20 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_37_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 24 = (-98:ℤ) := by decide +kernel
private theorem lpChunk35_37_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 26 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_37_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 28 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_37_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 32 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_37_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 34 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_37_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_37_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 40 = (-99:ℤ) := by decide +kernel
private theorem lpChunk35_37_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 42 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_37_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 44 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_37_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 48 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_37_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_37_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 56 = (-59:ℤ) := by decide +kernel
private theorem lpChunk35_37_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_37_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_37_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_37_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_37 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_37 j.val = lpChunkClaim35_37[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_37_0
  · exact lpChunk35_37_1
  · exact lpChunk35_37_2
  · exact lpChunk35_37_3
  · exact lpChunk35_37_4
  · exact lpChunk35_37_5
  · exact lpChunk35_37_6
  · exact lpChunk35_37_7
  · exact lpChunk35_37_8
  · exact lpChunk35_37_9
  · exact lpChunk35_37_10
  · exact lpChunk35_37_11
  · exact lpChunk35_37_12
  · exact lpChunk35_37_13
  · exact lpChunk35_37_14
  · exact lpChunk35_37_15
  · exact lpChunk35_37_16
  · exact lpChunk35_37_17
  · exact lpChunk35_37_18
  · exact lpChunk35_37_19
  · exact lpChunk35_37_20
  · exact lpChunk35_37_21
  · exact lpChunk35_37_22
  · exact lpChunk35_37_23
  · exact lpChunk35_37_24
  · exact lpChunk35_37_25
  · exact lpChunk35_37_26
  · exact lpChunk35_37_27
  · exact lpChunk35_37_28
  · exact lpChunk35_37_29
  · exact lpChunk35_37_30
  · exact lpChunk35_37_31
  · exact lpChunk35_37_32
  · exact lpChunk35_37_33
  · exact lpChunk35_37_34
  · exact lpChunk35_37_35
  · exact lpChunk35_37_36
  · exact lpChunk35_37_37
  · exact lpChunk35_37_38
  · exact lpChunk35_37_39
  · exact lpChunk35_37_40
  · exact lpChunk35_37_41
  · exact lpChunk35_37_42
  · exact lpChunk35_37_43
  · exact lpChunk35_37_44
  · exact lpChunk35_37_45
  · exact lpChunk35_37_46
  · exact lpChunk35_37_47
  · exact lpChunk35_37_48
  · exact lpChunk35_37_49
  · exact lpChunk35_37_50
  · exact lpChunk35_37_51
  · exact lpChunk35_37_52
  · exact lpChunk35_37_53
  · exact lpChunk35_37_54
  · exact lpChunk35_37_55
  · exact lpChunk35_37_56
  · exact lpChunk35_37_57
  · exact lpChunk35_37_58
  · exact lpChunk35_37_59
  · exact lpChunk35_37_60
  · exact lpChunk35_37_61
  · exact lpChunk35_37_62
  · exact lpChunk35_37_63
def lpNode35_37 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_37 := .leaf lpCombo35_37
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_37 lpCombo35_37 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_37[j]!)
    (by decide +kernel) lpAll35_37 (by decide +kernel))

#print axioms lpNode35_37

end UnionClosedBoundary.FiniteMask
