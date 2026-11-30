import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape5 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (5,0)]
def elevenSixShapeMask5 : ℕ := 32317006071311007298962968279132820423223593024363796434440041316671543565873440916351244591771371847086149164662580591029693953927426555290878070964232927695481445976665844136502242593753417365574610202650424305468123288740527986069345182600707793335155055488870009358517077286832777252562865057729531709228943077561263607903104272439999956067085492978564938102680241320640398099496994465906209396510474094085543397979368739086794572799533369234200999216018730602022705374745273152831923492968543993770580612325275982255795197317429444934474851545487458964741061916562950289834595688065052813922059934628090739222657
private theorem elevenSixShapeMaskOK5 : binaryLPSlots 11 elevenSixShape5 elevenSixShapeMask5 := by
  decide +kernel

private def elevenSixShapeRows5 : ShapeLPCombo 11 := [
  (117, .score 0), (117, .score 1), (117, .score 2), (117, .score 3), (117, .score 4),
  (117, .score 5), (300, .score 6), (11000, .known 2047), (7550, .known 2046), (7550, .known 2045),
  (7550, .known 2043), (7550, .known 2039), (7550, .known 2031), (7550, .known 2015)]

def elevenSixShapeProof5 : ShapeUnsat 11 elevenSixShape5 [] :=
  .leaf elevenSixShapeRows5 (lpPass_from_binaryGeneric elevenSixShape5 _
    [] elevenSixShapeRows5 elevenSixShapeMask5 elevenSixShapeMaskOK5
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof5
end UnionClosedBoundary.FiniteMask
