import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape4 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (4,1)]
def elevenSixShapeMask4 : ℕ := 32317006071311007298962968279132820423223593024363796434440041316671543565873440916351244591771371847086149164662580591029693953927426555290878070964232927695481445976665844136502242593753417365574610202650424305468123288740527986069345182600707793335155055488870009358517077286832777252566181216246946571246085488483436178809084974726028041465943871481731450949772967946689289117658466153292513013470397119998495599559976218556878975967592445282994475996896274367707846847784061907260348435908921974364212733717835272480447930896823886931578914299897877648834084642656806100882958581497074839396038589071514206267521
private theorem elevenSixShapeMaskOK4 : binaryLPSlots 11 elevenSixShape4 elevenSixShapeMask4 := by
  decide +kernel

private def elevenSixShapeRows4 : ShapeLPCombo 11 := [
  (14, .score 0), (7, .score 1), (14, .score 2), (14, .score 3), (13, .score 4),
  (14, .score 5), (26, .score 10), (28, .union 25 22), (18, .union 28 7), (17, .union 29 26),
  (48, .union 35 13), (64, .union 35 25), (51, .union 35 28), (28, .union 37 25), (59, .union 37 26),
  (57, .union 38 26), (50, .union 41 28), (26, .union 42 37), (57, .union 44 19), (64, .union 49 7),
  (23, .union 49 14), (7, .union 50 14), (72, .union 50 15), (63, .union 52 41), (40, .union 1027 7),
  (36, .union 1027 22), (27, .union 1029 14), (40, .union 1030 14), (36, .union 1030 26), (14, .union 1033 7),
  (13, .union 1033 50), (76, .union 1034 38), (27, .union 1036 7), (33, .union 1041 11), (76, .union 1042 11),
  (7, .union 1042 44), (33, .union 1044 49), (33, .union 1048 14), (27, .union 1057 11), (32, .union 1058 21),
  (27, .union 1058 42), (17, .union 1058 60), (27, .union 1060 19), (27, .union 1064 11), (33, .union 1072 14),
  (66, .union 1984 13), (80, .union 1984 23), (80, .union 1984 27), (88, .union 1984 56), (104, .union 1985 22),
  (72, .union 1985 43), (8, .union 1985 45), (80, .union 1986 30), (108, .union 1986 42), (56, .union 1986 52),
  (32, .union 1986 56), (30, .union 1988 38), (1, .union 1988 42), (50, .union 1988 44), (72, .union 1988 46),
  (31, .union 1988 50), (88, .union 1992 21), (17, .union 1992 57), (80, .union 1992 58), (36, .union 2000 19),
  (80, .union 2000 51), (80, .union 2000 54), (49, .union 2016 19), (72, .union 2016 39), (47, .union 2016 50),
  (17, .union 2016 53), (1100, .known 2047), (713, .known 2046), (861, .known 2045), (713, .known 2043),
  (713, .known 2039), (733, .known 2031), (713, .known 2015)]

def elevenSixShapeProof4 : ShapeUnsat 11 elevenSixShape4 [] :=
  .leaf elevenSixShapeRows4 (lpPass_from_binaryGeneric elevenSixShape4 _
    [] elevenSixShapeRows4 elevenSixShapeMask4 elevenSixShapeMaskOK4
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof4
end UnionClosedBoundary.FiniteMask
