import CardinalityTwelveSixTiedSixSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTiedSixRows0 : ShapeLPCombo 12 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (12, .score 5), (29, .score 6), (829, .known 4063), (829, .known 4079), (829, .known 4087),
  (829, .known 4091), (829, .known 4093), (829, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSixTiedSixNode0 : ShapeUnsat 12 cardinalityTwelveSixTiedSixShape cardinalityTwelveSixTiedSixFix0 :=
  .leaf cardinalityTwelveSixTiedSixRows0 (lpPass_from_twelveFast cardinalityTwelveSixTiedSixShape (shapeKnown 12 cardinalityTwelveSixTiedSixShape) cardinalityTwelveSixTiedSixFix0
    cardinalityTwelveSixTiedSixRows0 cardinalityTwelveSixTiedSixSlots cardinalityTwelveSixTiedSixSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSixTiedSixNode0
end UnionClosedBoundary.FiniteMask
