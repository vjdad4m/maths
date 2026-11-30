import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape75 : OmissionShape := [(1,0), (1,1), (3,0), (5,0)]
private def elevenTwoCombo75 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof75 : ShapeUnsat 11 elevenTwoShape75 [] := .leaf elevenTwoCombo75 (by decide +kernel)

def elevenTwoShape76 : OmissionShape := [(1,0), (1,1), (3,1), (3,1)]
private def elevenTwoCombo76 : ShapeLPCombo 11 := [
  (1, .score 6),
  (1, .score 10),
  (35, .known 2047),
  (30, .known 2046),
  (32, .known 2045)
]
def elevenTwoProof76 : ShapeUnsat 11 elevenTwoShape76 [] := .leaf elevenTwoCombo76 (by decide +kernel)

def elevenTwoShape77 : OmissionShape := [(1,0), (1,1), (3,1), (4,0)]
private def elevenTwoCombo77 : ShapeLPCombo 11 := [
  (1, .score 6),
  (1, .score 7),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof77 : ShapeUnsat 11 elevenTwoShape77 [] := .leaf elevenTwoCombo77 (by decide +kernel)

def elevenTwoShape78 : OmissionShape := [(1,0), (1,1), (3,5)]
private def elevenTwoCombo78 : ShapeLPCombo 11 := [
  (22, .union 7 385),
  (22, .union 7 1089),
  (80, .union 7 1217),
  (114, .union 7 1345),
  (92, .union 7 1408),
  (22, .union 7 1537),
  (41, .union 69 641),
  (143, .union 69 1665),
  (22, .union 70 193),
  (57, .union 70 1153),
  (107, .union 70 1281),
  (130, .union 71 769),
  (83, .union 71 1217),
  (184, .union 133 1281),
  (186, .union 134 577),
  (84, .union 135 321),
  (22, .union 135 1153),
  (107, .union 135 1537),
  (98, .union 193 519),
  (110, .union 193 1031),
  (35, .union 193 1344),
  (49, .union 193 1345),
  (184, .union 261 1537),
  (105, .union 262 577),
  (81, .union 262 641),
  (83, .union 263 449),
  (45, .union 263 1089),
  (55, .union 263 1408),
  (30, .union 263 1793),
  (146, .union 321 517),
  (83, .union 321 641),
  (164, .union 385 518),
  (109, .union 385 1030),
  (18, .union 385 1156),
  (97, .union 448 1600),
  (50, .union 448 1793),
  (80, .union 449 1601),
  (38, .union 517 705),
  (22, .union 518 769),
  (22, .union 519 577),
  (22, .union 519 641),
  (71, .union 519 1153),
  (81, .union 641 1031),
  (4, .union 641 1216),
  (18, .union 644 833),
  (62, .union 704 1344),
  (50, .union 704 1664),
  (35, .union 704 1792),
  (79, .union 705 1153),
  (46, .union 705 1409),
  (78, .union 769 1030),
  (83, .union 769 1153),
  (18, .union 772 1089),
  (50, .union 832 896),
  (40, .union 832 1600),
  (57, .union 832 1664),
  (86, .union 833 1029),
  (18, .union 833 1092),
  (40, .union 833 1409),
  (47, .union 896 1089),
  (40, .union 896 1664),
  (10, .union 896 1792),
  (163, .union 897 1089),
  (77, .union 1029 1409),
  (20, .union 1029 1665),
  (22, .union 1031 1281),
  (18, .union 1089 1284),
  (50, .union 1216 1344),
  (93, .union 1216 1792),
  (10, .union 1600 1792),
  (83, .union 1601 1793),
  (42, .score 2),
  (24, .score 6),
  (24, .score 7),
  (24, .score 8),
  (24, .score 9),
  (24, .score 10),
  (1792, .known 2047),
  (1622, .known 2046),
  (1629, .known 2045)
]
private def elevenTwoMask78 : ℕ := 30675908106752245636939192874346394530114632680410842210147862390619969847822140928107703253111764466102346482062907100118916047347162840652069611937804498035570052246962330524238534613489396163921106583777063441568950023313165183094308762815535576742170545415023659012477674688213536266310613730280698562338500360397095140979543019182272927281201758927462619917611231665592355621480250525792010923769844366419215600659197714016546885736164349987621626114476765491428281571964092636161655284818274456715482507423610165638992123672092158693524481427880341810422118934061265338955141820692830715338399709036601562628225
private theorem elevenTwoMask78_checked : binaryLPSlots 11 elevenTwoShape78 elevenTwoMask78 := by decide +kernel
def elevenTwoProof78 : ShapeUnsat 11 elevenTwoShape78 [] := .leaf elevenTwoCombo78 (lpPass_from_binaryGeneric elevenTwoShape78 (shapeKnown 11 elevenTwoShape78) [] elevenTwoCombo78 elevenTwoMask78 elevenTwoMask78_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
