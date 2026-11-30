import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape16 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (4,1)]
def elevenFiveShapeMask16 : ℕ := 32317006063786732787483141254572948039305654142073537373801777320341311890085781722316345739911753903510925324752044961768089616641640861180862037849733086552843284326203960297864202323908278224094698862001329575174312717688764816659279121169420372033593092981386750409077904480888590951361657487293821969199735457050241343206813293104618658118381273284189433786529863099892006478925961462710249906420730935119025620440986956163819861580861922054032756678818223169711789545278491327397764718259825519566929309373706356346123719712443968675402173558561118271840276529649645845215414019436269158663316002719047866181761
private theorem elevenFiveShapeMaskOK16 : binaryLPSlots 11 elevenFiveShape16 elevenFiveShapeMask16 := by
  decide +kernel

private def elevenFiveShapeRows16 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (31, .score 5),
  (38, .score 10), (1100, .known 2047), (835, .known 2046), (835, .known 2045), (835, .known 2043),
  (835, .known 2039), (1000, .known 2031)]

def elevenFiveShapeProof16 : ShapeUnsat 11 elevenFiveShape16 [] :=
  .leaf elevenFiveShapeRows16 (lpPass_from_binaryGeneric elevenFiveShape16 _
    [] elevenFiveShapeRows16 elevenFiveShapeMask16 elevenFiveShapeMaskOK16
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof16
end UnionClosedBoundary.FiniteMask
