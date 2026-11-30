import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape17 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (5,0)]
def elevenFiveShapeMask17 : ℕ := 32317006063786732787483141254572948039305654142073537373801777320341311890085781722316345739911753903510925324752044961768089616641640861180862037849733086552843284326203960297864202323908278224094698862001329575174312717688764816659279121169420372033593092981386750409077904480888590951358341328777179186942117325289373498452807784275348016530198845128492177524724626627601029375693734662960104702054899403352350263514205434824840200456512860331255020851628998412971931780731703994484374335882188022704388727084402126065165712889779107216477371853245696366244314075690782909872670687079497447909755150408034822449281
private theorem elevenFiveShapeMaskOK17 : binaryLPSlots 11 elevenFiveShape17 elevenFiveShapeMask17 := by
  decide +kernel

private def elevenFiveShapeRows17 : ShapeLPCombo 11 := [
  (4, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (43, .score 5),
  (42, .score 6), (1100, .known 2047), (921, .known 2046), (921, .known 2045), (921, .known 2043),
  (921, .known 2039), (1000, .known 2031)]

def elevenFiveShapeProof17 : ShapeUnsat 11 elevenFiveShape17 [] :=
  .leaf elevenFiveShapeRows17 (lpPass_from_binaryGeneric elevenFiveShape17 _
    [] elevenFiveShapeRows17 elevenFiveShapeMask17 elevenFiveShapeMaskOK17
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof17
end UnionClosedBoundary.FiniteMask
