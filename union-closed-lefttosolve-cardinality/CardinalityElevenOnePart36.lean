import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape165 : OmissionShape := [(1,2), (3,1), (4,0)]
private def elevenOneCombo165 : ShapeLPCombo 11 := [
  (2, .score 6),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof165 : ShapeUnsat 11 elevenOneShape165 [] := .leaf elevenOneCombo165 (by decide +kernel)

def elevenOneShape166 : OmissionShape := [(1,2), (3,5)]
private def elevenOneCombo166 : ShapeLPCombo 11 := [
  (230, .union 7 448),
  (42, .union 70 1472),
  (15, .union 71 642),
  (5, .union 71 704),
  (42, .union 134 1344),
  (20, .union 135 1472),
  (169, .union 194 1664),
  (40, .union 194 1920),
  (10, .union 196 832),
  (43, .union 196 1408),
  (156, .union 196 1856),
  (42, .union 262 704),
  (20, .union 263 1472),
  (161, .union 322 1664),
  (49, .union 322 1792),
  (7, .union 324 1344),
  (90, .union 324 1728),
  (112, .union 324 1792),
  (129, .union 386 704),
  (7, .union 386 1408),
  (73, .union 386 1728),
  (209, .union 388 1600),
  (20, .union 448 519),
  (92, .union 448 1282),
  (34, .union 448 1284),
  (47, .union 518 1472),
  (7, .union 519 1664),
  (152, .union 578 896),
  (62, .union 578 1792),
  (214, .union 580 1216),
  (40, .union 642 832),
  (159, .union 642 1792),
  (214, .union 644 832),
  (42, .union 704 1030),
  (102, .union 704 1154),
  (62, .union 704 1156),
  (120, .union 770 1216),
  (94, .union 770 1344),
  (42, .union 772 1216),
  (173, .union 772 1600),
  (117, .union 832 1282),
  (209, .union 896 1090),
  (20, .union 896 1156),
  (38, .union 960 1156),
  (177, .union 960 1540),
  (20, .union 1031 1472),
  (164, .union 1092 1408),
  (46, .union 1092 1664),
  (108, .union 1154 1344),
  (89, .union 1156 1344),
  (175, .union 1284 1920),
  (37, .union 1344 1540),
  (163, .union 1408 1538),
  (59, .union 1472 1856),
  (52, .union 1538 1728),
  (51, .score 1),
  (51, .score 2),
  (27, .score 6),
  (27, .score 7),
  (27, .score 8),
  (26, .score 9),
  (27, .score 10),
  (2589, .known 2047),
  (2354, .known 2046)
]
private def elevenOneMask166 : ℕ := 26888758957770486916329415976278938415285665682829256752104916416469356286362617356736381863838707124608229632425511161832630115575908168966628919105976781931140116547209871375552714781167975290339087506065209762403025444477293976314268602779746875229569225721379447780653704395292947162436229538559921367715485127190463993044540717004318996145788158866554213552210865555498041996884510789731464400733062481269748396140603859931988643372441400721309880971925488177946861779350330697888236728652184604580205004646084314435618882331846443894473266927497154708090740228732209664627651807236526723221732949318961301815425
private theorem elevenOneMask166_checked : binaryLPSlots 11 elevenOneShape166 elevenOneMask166 := by decide +kernel
def elevenOneProof166 : ShapeUnsat 11 elevenOneShape166 [] := .leaf elevenOneCombo166 (lpPass_from_binaryGeneric elevenOneShape166 (shapeKnown 11 elevenOneShape166) [] elevenOneCombo166 elevenOneMask166 elevenOneMask166_checked (by decide +kernel) (by decide +kernel))

def elevenOneShape167 : OmissionShape := [(1,2), (4,0), (4,0)]
private def elevenOneCombo167 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof167 : ShapeUnsat 11 elevenOneShape167 [] := .leaf elevenOneCombo167 (by decide +kernel)

def elevenOneShape168 : OmissionShape := [(1,2), (4,4)]
private def elevenOneCombo168 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 7),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof168 : ShapeUnsat 11 elevenOneShape168 [] := .leaf elevenOneCombo168 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
