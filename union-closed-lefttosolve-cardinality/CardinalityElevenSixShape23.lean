import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape23 : OmissionShape := [(1,0), (1,1), (1,1), (1,1), (1,1), (1,1)]
def elevenSixShapeMask23 : ℕ := 30795737708391043465345920568559496654165676780642382684082754380104465674612732312500213935748764578283414648721209310603871542167251970204629232437909086660955081933205201712870177440898341730758601312261939214660152252518224740508069716564361473511402602904955404607624089512469982389185433533153256025755062672894656523392341156734990234771258161386478100277033705404725102237155258376558686339939627159818822883488841125926294669676678135750985484941117429061875718781250968454022676966858499429474776735651970492870430032335143583941299540302405815593021768213870359758252845920104327388242031720220063122325633
private theorem elevenSixShapeMaskOK23 : binaryLPSlots 11 elevenSixShape23 elevenSixShapeMask23 := by
  decide +kernel

private def elevenSixShapeRows23 : ShapeLPCombo 11 := [
  (7, .score 0), (19, .score 2), (19, .score 4), (19, .score 6), (19, .score 8),
  (19, .score 10), (22, .union 69 21), (67, .union 69 22), (7, .union 88 23), (11, .union 88 70),
  (22, .union 97 28), (11, .union 100 22), (61, .union 100 25), (11, .union 100 88), (22, .union 102 31),
  (22, .union 102 81), (11, .union 113 84), (46, .union 113 100), (11, .union 120 71), (35, .union 120 101),
  (22, .union 120 102), (111, .union 121 103), (67, .union 261 21), (22, .union 261 97), (119, .union 262 97),
  (11, .union 262 100), (11, .union 262 112), (89, .union 263 89), (11, .union 263 113), (67, .union 273 81),
  (22, .union 273 112), (11, .union 276 25), (130, .union 280 70), (111, .union 481 30), (89, .union 1029 31),
  (11, .union 1030 400), (130, .union 1030 448), (100, .union 1031 353), (22, .union 1041 112), (11, .union 1041 280),
  (11, .union 1041 321), (44, .union 1041 352), (11, .union 1044 30), (85, .union 1048 352), (56, .union 1048 385),
  (100, .union 1049 389), (67, .union 1089 321), (22, .union 1089 385), (11, .union 1092 336), (11, .union 1104 385),
  (11, .union 1120 324), (119, .union 1120 385), (11, .union 1120 400), (100, .union 1121 281), (89, .union 1281 7),
  (4, .union 1284 7), (7, .union 1284 25), (11, .union 1296 321), (11, .union 1344 385), (2, .union 1408 71),
  (111, .union 1408 88), (11, .union 1408 352), (17, .union 1408 449), (93, .union 1409 23), (7, .union 1409 28),
  (111, .union 1537 28), (107, .union 1537 400), (56, .union 1540 97), (85, .union 1540 112), (7, .union 1541 25),
  (44, .union 1541 30), (4, .union 1541 120), (44, .union 1541 390), (22, .union 1542 102), (39, .union 1542 120),
  (22, .union 1542 390), (83, .union 1542 401), (111, .union 1543 408), (11, .union 1552 89), (130, .union 1552 388),
  (100, .union 1553 480), (31, .union 1560 113), (22, .union 1560 120), (52, .union 1560 391), (17, .union 1560 401),
  (44, .union 1560 480), (59, .union 1561 391), (52, .union 1561 408), (93, .union 1600 7), (48, .union 1600 25),
  (100, .union 1601 409), (100, .union 1632 29), (11, .union 1632 409), (56, .union 1632 449), (83, .union 1633 25),
  (28, .union 1633 449), (33, .union 1792 7), (63, .union 1792 22), (11, .union 1792 388), (11, .union 1792 448),
  (22, .union 1792 480), (100, .union 1793 390), (87, .union 1920 71), (65, .union 1920 101), (11, .union 1920 400),
  (4, .union 1920 408), (78, .union 1921 102), (33, .union 1921 120), (1100, .known 2047), (844, .known 2046),
  (1000, .known 2045), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919), (1000, .known 1535)]

def elevenSixShapeProof23 : ShapeUnsat 11 elevenSixShape23 [] :=
  .leaf elevenSixShapeRows23 (lpPass_from_binaryGeneric elevenSixShape23 _
    [] elevenSixShapeRows23 elevenSixShapeMask23 elevenSixShapeMaskOK23
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof23
end UnionClosedBoundary.FiniteMask
