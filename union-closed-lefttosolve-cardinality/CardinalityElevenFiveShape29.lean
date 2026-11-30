import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape29 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (4,0)]
def elevenFiveShapeMask29 : ℕ := 32316514879175786352523496892932805130819629389100723235888233824127450907162401096512774470507167550922547930210057083309896760911440367631040553364283795118621803305683692789709184123036494676277372370236455167543385649171435072862677362408582099432627331832229800072725262398471691175190527381478180368216803065594074907913204275822468566559470595163985254813733553644274864289404912330355039865764804354167703657557757150319768710373242496818072845138587864619436620586957715826422939662822863791367678416156754852430660317169351621402016598508469685102646316120894210431818216780038169977285096161811292066676865
private theorem elevenFiveShapeMaskOK29 : binaryLPSlots 11 elevenFiveShape29 elevenFiveShapeMask29 := by
  decide +kernel

private def elevenFiveShapeRows29 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (23, .score 4), (23, .score 6),
  (22, .score 7), (1100, .known 2047), (782, .known 2046), (782, .known 2045), (782, .known 2043),
  (1000, .known 2039), (1000, .known 2015)]

def elevenFiveShapeProof29 : ShapeUnsat 11 elevenFiveShape29 [] :=
  .leaf elevenFiveShapeRows29 (lpPass_from_binaryGeneric elevenFiveShape29 _
    [] elevenFiveShapeRows29 elevenFiveShapeMask29 elevenFiveShapeMaskOK29
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof29
end UnionClosedBoundary.FiniteMask
