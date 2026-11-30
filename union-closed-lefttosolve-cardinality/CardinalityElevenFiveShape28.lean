import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape28 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (3,1)]
def elevenFiveShapeMask28 : ℕ := 32316514879175786352523496892932805130819629389100723235888233824127450907162401096512774470507167550922547930210057083309896760911440367631040553364283795118621803305683692789709184123036494676277372370236455167543385649171435072862677362408582099432627331832229800072786433796195051202949200115597506575035781849744417154416987847720856742576530500723871574018910756830125607993227495492772686961246221171157454747740953983090819691523062672883994821787880166716616139383331750426102038384687285868772893794432781677601052207565254264946231199477574276443993350052205931801116044574213232204519384447334921817030785
private theorem elevenFiveShapeMaskOK28 : binaryLPSlots 11 elevenFiveShape28 elevenFiveShapeMask28 := by
  decide +kernel

private def elevenFiveShapeRows28 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (23, .score 4), (23, .score 6),
  (24, .score 10), (1100, .known 2047), (789, .known 2046), (789, .known 2045), (789, .known 2043),
  (1000, .known 2039), (1000, .known 2015)]

def elevenFiveShapeProof28 : ShapeUnsat 11 elevenFiveShape28 [] :=
  .leaf elevenFiveShapeRows28 (lpPass_from_binaryGeneric elevenFiveShape28 _
    [] elevenFiveShapeRows28 elevenFiveShapeMask28 elevenFiveShapeMaskOK28
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof28
end UnionClosedBoundary.FiniteMask
