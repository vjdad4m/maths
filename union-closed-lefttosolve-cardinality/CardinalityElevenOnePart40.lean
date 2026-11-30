import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape184 : OmissionShape := [(1,3), (3,0), (3,1)]
private def elevenOneCombo184 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (14, .score 4),
  (15, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof184 : ShapeUnsat 11 elevenOneShape184 [] := .leaf elevenOneCombo184 (by decide +kernel)

def elevenOneShape185 : OmissionShape := [(1,3), (3,0), (4,0)]
private def elevenOneCombo185 : ShapeLPCombo 11 := [
  (2, .score 4),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof185 : ShapeUnsat 11 elevenOneShape185 [] := .leaf elevenOneCombo185 (by decide +kernel)

def elevenOneShape186 : OmissionShape := [(1,3), (3,4)]
private def elevenOneCombo186 : ShapeLPCombo 11 := [
  (72, .union 14 140),
  (150, .union 14 772),
  (88, .union 15 262),
  (162, .union 15 642),
  (33, .union 134 644),
  (189, .union 134 1544),
  (69, .union 138 644),
  (64, .union 138 1288),
  (89, .union 138 1544),
  (91, .union 140 776),
  (84, .union 140 1664),
  (134, .union 262 648),
  (33, .union 266 770),
  (189, .union 266 1284),
  (39, .union 268 392),
  (208, .union 268 1156),
  (96, .union 386 524),
  (33, .union 386 642),
  (94, .union 386 772),
  (189, .union 388 1030),
  (39, .union 388 1156),
  (19, .union 388 1792),
  (83, .union 392 518),
  (125, .union 392 524),
  (63, .union 518 776),
  (107, .union 518 1792),
  (151, .union 522 1540),
  (102, .union 522 1664),
  (58, .union 524 1282),
  (58, .union 642 1284),
  (176, .union 644 1036),
  (145, .union 648 1288),
  (187, .union 770 1034),
  (33, .union 770 1538),
  (35, .union 772 1034),
  (124, .union 776 1408),
  (32, .union 896 1036),
  (150, .union 896 1154),
  (96, .union 896 1538),
  (33, .union 1030 1540),
  (39, .union 1036 1288),
  (72, .union 1154 1282),
  (95, .union 1160 1540),
  (153, .union 1160 1792),
  (92, .union 1282 1664),
  (124, .union 1408 1538),
  (39, .score 1),
  (36, .score 2),
  (36, .score 3),
  (36, .score 7),
  (36, .score 8),
  (31, .score 9),
  (36, .score 10),
  (2750, .known 2047),
  (2500, .known 2046)
]
def elevenOneProof186 : ShapeUnsat 11 elevenOneShape186 [] := .leaf elevenOneCombo186 (by decide +kernel)

def elevenOneShape187 : OmissionShape := [(1,3), (4,3)]
private def elevenOneCombo187 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof187 : ShapeUnsat 11 elevenOneShape187 [] := .leaf elevenOneCombo187 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
