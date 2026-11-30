import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape10 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (5,1)]
def elevenFiveShapeMask10 : ℕ := 32317006063786617976165522238657656293206046019226822739721872561674375698806549122536163322631909854164862470384370545636051323118427882273176032966415299384857099051520573123123012168264512276536998057690101409055991584104611805136308386518824801851993642878199075188451844923198070562773423046860700418561417210803930302431808648633024273086631244404579688165586556720050347040979465064856576225747572753085295341588170463212315747584782410316683234158872082905853855230119439108312501214446394535083002101071591597610046582811174506571284828543410350931869055917434357610857693177284243467272227755296941805201537
private theorem elevenFiveShapeMaskOK10 : binaryLPSlots 11 elevenFiveShape10 elevenFiveShapeMask10 := by
  decide +kernel

private def elevenFiveShapeRows10 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (42, .score 10), (1100, .known 2047), (755, .known 2046), (755, .known 2045), (755, .known 2043),
  (755, .known 2039), (755, .known 2031)]

def elevenFiveShapeProof10 : ShapeUnsat 11 elevenFiveShape10 [] :=
  .leaf elevenFiveShapeRows10 (lpPass_from_binaryGeneric elevenFiveShape10 _
    [] elevenFiveShapeRows10 elevenFiveShapeMask10 elevenFiveShapeMaskOK10
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof10
end UnionClosedBoundary.FiniteMask
