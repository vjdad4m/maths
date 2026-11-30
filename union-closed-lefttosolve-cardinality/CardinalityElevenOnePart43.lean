import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape200 : OmissionShape := [(1,4), (4,2)]
private def elevenOneCombo200 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof200 : ShapeUnsat 11 elevenOneShape200 [] := .leaf elevenOneCombo200 (by decide +kernel)

def elevenOneShape201 : OmissionShape := [(1,4), (5,1)]
private def elevenOneCombo201 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof201 : ShapeUnsat 11 elevenOneShape201 [] := .leaf elevenOneCombo201 (by decide +kernel)

def elevenOneShape206 : OmissionShape := [(1,5), (3,2)]
private def elevenOneCombo206 : ShapeLPCombo 11 := [
  (123, .union 14 518),
  (1064, .union 14 548),
  (123, .union 14 1034),
  (780, .union 14 1042),
  (514, .union 14 1048),
  (181, .union 14 1060),
  (914, .union 14 1984),
  (174, .union 22 524),
  (1550, .union 22 536),
  (1395, .union 22 1034),
  (649, .union 22 1036),
  (27, .union 22 1058),
  (1822, .union 26 1060),
  (1972, .union 26 1072),
  (2125, .union 28 546),
  (388, .union 28 552),
  (1281, .union 28 1064),
  (1063, .union 30 532),
  (552, .union 30 1568),
  (123, .union 38 518),
  (1614, .union 38 552),
  (123, .union 38 1060),
  (87, .union 38 1064),
  (1752, .union 38 1984),
  (809, .union 42 524),
  (1093, .union 42 530),
  (123, .union 42 552),
  (1122, .union 42 1030),
  (552, .union 42 1544),
  (123, .union 44 524),
  (1127, .union 44 530),
  (351, .union 44 1044),
  (2098, .union 44 1058),
  (671, .union 50 536),
  (496, .union 50 1036),
  (1870, .union 50 1044),
  (758, .union 50 1064),
  (1441, .union 52 1042),
  (1706, .union 52 1048),
  (647, .union 52 1552),
  (865, .union 54 58),
  (1158, .union 54 532),
  (1574, .union 56 522),
  (1061, .union 56 548),
  (608, .union 56 1034),
  (552, .union 56 1540),
  (981, .union 58 1036),
  (177, .union 58 2000),
  (1020, .union 60 524),
  (1003, .union 60 1030),
  (1880, .union 518 560),
  (552, .union 522 1538),
  (341, .union 560 1984),
  (249, .union 1072 1984),
  (279, .score 1),
  (279, .score 2),
  (279, .score 3),
  (266, .score 4),
  (279, .score 5),
  (504, .score 9),
  (504, .score 10),
  (26300, .known 2047),
  (23909, .known 2046)
]
private def elevenOneMask206 : ℕ := 26930838392759172750011761104045916121296582342979007494211853152652842091391759085382348903018580680873075368681809206756957764217721016029850497426338964259071072712299257833915798483559914140984479753892798214021250939210443896007614454217376157426762744413166827193592526879006071605891494360239774457640157442983580217538535274751428650347609664777021569880558484592837524337698158667514979377498403631778169897725669955595915719061074816313117607279580262664046346876262755086540154525937080426906218283598277238809078379822854189143734612204709132915362645141719741308287559915776848989431727418588365938769921
private theorem elevenOneMask206_checked : binaryLPSlots 11 elevenOneShape206 elevenOneMask206 := by decide +kernel
def elevenOneProof206 : ShapeUnsat 11 elevenOneShape206 [] := .leaf elevenOneCombo206 (lpPass_from_binaryGeneric elevenOneShape206 (shapeKnown 11 elevenOneShape206) [] elevenOneCombo206 elevenOneMask206 elevenOneMask206_checked (by decide +kernel) (by decide +kernel))

def elevenOneShape207 : OmissionShape := [(1,5), (4,1)]
private def elevenOneCombo207 : ShapeLPCombo 11 := [
  (6, .score 1),
  (6, .score 2),
  (6, .score 3),
  (6, .score 4),
  (6, .score 5),
  (14, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof207 : ShapeUnsat 11 elevenOneShape207 [] := .leaf elevenOneCombo207 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
