import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape11 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (6,0)]
def elevenFiveShapeMask11 : ℕ := 32317006063786617976165522238657656293206046019226822739721872561674375698806549122536163322631909854164862470384370545636051323118427882273176032966415299384857099051520573123123012168264512276536998057690101409055991584104611805136308386518824801851993642878199075188451844923198070562773423046859928327070866610785096888801479502163407027578484720271194660545345690537288940762279369989196021662127310664724867152046699557699225851787501278597415559395660303501286918188605330496419824354968536192321529440709200086363990929114687132571431626042093165821771070411935886789154592654776625964215797307206161083721857
private theorem elevenFiveShapeMaskOK11 : binaryLPSlots 11 elevenFiveShape11 elevenFiveShapeMask11 := by
  decide +kernel

private def elevenFiveShapeRows11 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (42, .score 5), (1100, .known 2047), (755, .known 2046), (755, .known 2045), (755, .known 2043),
  (755, .known 2039), (755, .known 2031)]

def elevenFiveShapeProof11 : ShapeUnsat 11 elevenFiveShape11 [] :=
  .leaf elevenFiveShapeRows11 (lpPass_from_binaryGeneric elevenFiveShape11 _
    [] elevenFiveShapeRows11 elevenFiveShapeMask11 elevenFiveShapeMaskOK11
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof11
end UnionClosedBoundary.FiniteMask
