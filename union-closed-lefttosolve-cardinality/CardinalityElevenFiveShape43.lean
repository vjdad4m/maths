import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape43 : OmissionShape := [(1,0), (1,1), (1,1), (1,1), (1,1), (2,0)]
def elevenFiveShapeMask43 : ℕ := 30795737708391043465345920568559496654165676780642382684082754380104465674612732312500213935748764578283414648721209310603871542167251970204629232437909084364104032954694858642664052431077550178279283048584006523633283429656903802261265619850810763338669681611754007103391965121605680157683806056687741191400151933101525492514186895967986600313365850775204375079189552037145099622871492361966831994969675738043264241937891784604657108784658461637896113535743215971329231953182437128145074228084425864451009669070603154889469798738686633096718714186167756748722726046005145600437183315820277427849771402347463615447169
private theorem elevenFiveShapeMaskOK43 : binaryLPSlots 11 elevenFiveShape43 elevenFiveShapeMask43 := by
  decide +kernel

private def elevenFiveShapeRows43 : ShapeLPCombo 11 := [
  (6, .score 0), (20, .score 2), (20, .score 4), (20, .score 6), (20, .score 8),
  (15, .score 9), (44, .union 70 25), (49, .union 70 28), (102, .union 88 7), (75, .union 97 28),
  (56, .union 100 25), (22, .union 100 88), (1, .union 100 89), (85, .union 102 89), (6, .union 103 30),
  (31, .union 112 100), (15, .union 121 69), (15, .union 261 21), (77, .union 262 97), (48, .union 262 112),
  (52, .union 263 113), (82, .union 273 22), (61, .union 281 102), (15, .union 321 100), (38, .union 385 81),
  (46, .union 385 112), (39, .union 385 113), (49, .union 388 352), (119, .union 390 120), (49, .union 400 352),
  (31, .union 400 388), (77, .union 401 31), (13, .union 401 101), (100, .union 408 391), (31, .union 448 388),
  (31, .union 448 400), (91, .union 449 29), (41, .union 480 23), (91, .union 481 71), (67, .union 1537 21),
  (67, .union 1537 69), (67, .union 1537 321), (13, .union 1537 388), (36, .union 1537 448), (89, .union 1540 25),
  (67, .union 1540 97), (91, .union 1541 353), (40, .union 1541 480), (30, .union 1542 281), (25, .union 1542 389),
  (37, .union 1542 408), (19, .union 1543 263), (4, .union 1543 400), (26, .union 1543 448), (71, .union 1552 7),
  (44, .union 1552 81), (9, .union 1552 120), (20, .union 1552 263), (12, .union 1552 385), (76, .union 1553 385),
  (56, .union 1553 409), (31, .union 1560 70), (26, .union 1560 352), (9, .union 1560 400), (15, .union 1560 1543),
  (95, .union 1561 1542), (31, .union 1600 25), (125, .union 1600 280), (66, .union 1601 389), (65, .union 1601 480),
  (9, .union 1604 408), (9, .union 1616 385), (50, .union 1632 23), (5, .union 1632 89), (94, .union 1632 103),
  (27, .union 1632 390), (9, .union 1632 481), (44, .union 1633 409), (105, .union 1633 1560), (46, .union 1792 7),
  (43, .union 1792 22), (67, .union 1792 261), (131, .union 1793 30), (9, .union 1796 30), (9, .union 1808 120),
  (9, .union 1856 120), (23, .union 1920 31), (78, .union 1920 101), (85, .union 1920 121), (1, .union 1921 401),
  (85, .union 1921 1543), (9, .union 1921 1556), (54, .union 1921 1561), (1100, .known 2047), (872, .known 2046),
  (1000, .known 2045), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919)]

def elevenFiveShapeProof43 : ShapeUnsat 11 elevenFiveShape43 [] :=
  .leaf elevenFiveShapeRows43 (lpPass_from_binaryGeneric elevenFiveShape43 _
    [] elevenFiveShapeRows43 elevenFiveShapeMask43 elevenFiveShapeMaskOK43
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof43
end UnionClosedBoundary.FiniteMask
