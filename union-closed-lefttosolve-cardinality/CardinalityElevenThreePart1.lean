import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape5 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (2,1), (3,0)]
private def elevenThreeCombo5 : ShapeLPCombo 11 := [
  (14, .union 7 152),
  (4, .union 7 224),
  (20, .union 7 1816),
  (2, .union 25 131),
  (4, .union 25 224),
  (12, .union 25 226),
  (20, .union 25 1795),
  (14, .union 26 134),
  (7, .union 26 228),
  (10, .union 26 229),
  (7, .union 26 1793),
  (19, .union 27 224),
  (11, .union 27 1796),
  (4, .union 28 133),
  (6, .union 28 1794),
  (7, .union 28 1797),
  (20, .union 28 1798),
  (7, .union 29 229),
  (4, .union 29 1794),
  (20, .union 29 1796),
  (24, .union 30 225),
  (7, .union 30 1797),
  (17, .union 31 1793),
  (12, .union 131 1794),
  (10, .union 133 1793),
  (10, .union 224 1794),
  (7, .union 225 1797),
  (16, .union 226 1792),
  (2, .union 226 1796),
  (24, .union 228 1792),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (3, .score 3),
  (5, .score 7),
  (5, .score 8),
  (201, .known 2047),
  (147, .known 2046),
  (147, .known 2045),
  (147, .known 2043)
]
def elevenThreeProof5 : ShapeUnsat 11 elevenThreeShape5 [] := .leaf elevenThreeCombo5 (by decide +kernel)

def elevenThreeShape7 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (3,0), (3,0)]
private def elevenThreeCombo7 : ShapeLPCombo 11 := [
  (5, .union 7 224),
  (14, .union 7 248),
  (5, .union 7 1795),
  (14, .union 7 1816),
  (6, .union 25 229),
  (17, .union 25 230),
  (16, .union 25 1794),
  (9, .union 26 225),
  (11, .union 26 228),
  (1, .union 26 229),
  (17, .union 26 1797),
  (2, .union 26 1798),
  (19, .union 27 224),
  (12, .union 27 1795),
  (22, .union 28 225),
  (17, .union 28 226),
  (4, .union 29 1792),
  (4, .union 29 1794),
  (24, .union 29 1796),
  (1, .union 30 225),
  (6, .union 30 229),
  (17, .union 30 1793),
  (7, .union 30 1796),
  (5, .union 31 227),
  (1, .union 31 228),
  (12, .union 31 1792),
  (15, .union 224 1798),
  (14, .union 226 1793),
  (12, .union 227 1794),
  (20, .union 228 1792),
  (4, .union 229 1792),
  (7, .union 248 1816),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (3, .score 3),
  (5, .score 5),
  (5, .score 8),
  (203, .known 2047),
  (147, .known 2046),
  (147, .known 2045),
  (147, .known 2043)
]
def elevenThreeProof7 : ShapeUnsat 11 elevenThreeShape7 [] := .leaf elevenThreeCombo7 (by decide +kernel)

def elevenThreeShape8 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (3,3)]
private def elevenThreeCombo8 : ShapeLPCombo 11 := [
  (146, .union 7 770),
  (111, .union 7 1050),
  (69, .union 7 1282),
  (46, .union 7 1792),
  (42, .union 25 259),
  (151, .union 25 262),
  (56, .union 25 1284),
  (51, .union 25 1537),
  (58, .union 25 1540),
  (42, .union 26 262),
  (227, .union 26 517),
  (89, .union 26 1284),
  (84, .union 27 769),
  (173, .union 27 1538),
  (33, .union 27 1540),
  (42, .union 28 261),
  (140, .union 28 772),
  (55, .union 28 1282),
  (122, .union 28 1537),
  (126, .union 29 259),
  (117, .union 29 1031),
  (47, .union 29 1540),
  (33, .union 259 517),
  (9, .union 259 1048),
  (34, .union 259 1540),
  (92, .union 261 536),
  (111, .union 261 1030),
  (52, .union 262 1050),
  (233, .union 280 1029),
  (33, .union 515 1029),
  (239, .union 515 1048),
  (11, .union 517 1048),
  (104, .union 518 1027),
  (146, .union 518 1281),
  (22, .union 518 1282),
  (6, .union 536 1029),
  (161, .union 536 1030),
  (162, .union 540 1027),
  (62, .union 769 1031),
  (6, .union 772 1027),
  (16, .score 0),
  (16, .score 1),
  (16, .score 2),
  (34, .score 3),
  (34, .score 8),
  (30, .score 9),
  (30, .score 10),
  (1959, .known 2047),
  (1440, .known 2046),
  (1440, .known 2045),
  (1440, .known 2043)
]
def elevenThreeProof8 : ShapeUnsat 11 elevenThreeShape8 [] := .leaf elevenThreeCombo8 (by decide +kernel)

def elevenThreeShape9 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (4,2)]
private def elevenThreeCombo9 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (31, .known 2047),
  (22, .known 2046),
  (22, .known 2045),
  (22, .known 2043)
]
def elevenThreeProof9 : ShapeUnsat 11 elevenThreeShape9 [] := .leaf elevenThreeCombo9 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
