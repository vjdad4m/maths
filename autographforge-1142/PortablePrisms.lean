import AttachmentKit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Explicit, kernel-checked local gadgets. At p=0 subdivide K_{3,3};
for p≥1 subdivide an edge of the prism on two cycles of length p+3. -/
namespace CubicAttachment
namespace Prisms
open Finset SimpleGraph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

private def M0 : Fin 7 → ℕ := ![112,56,56,70,7,7,9]
private def par0 : Fin 7 → Fin 7 := ![6,3,3,6,0,0,6]
private def lev0 : Fin 7 → ℕ := ![1,2,2,1,2,2,0]
def p0 : Kit where
  size := 7
  port := 6
  bit := fun a b => (M0 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par0
  level := lev0
  parentOK := by decide

private def M1 : Fin 9 → ℕ := ![280,292,74,133,161,82,164,88,3]
private def par1 : Fin 9 → Fin 9 := ![8,8,1,0,0,1,2,3,8]
private def lev1 : Fin 9 → ℕ := ![1,1,2,2,2,2,3,3,0]
def p1 : Kit where
  size := 9
  port := 8
  bit := fun a b => (M1 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par1
  level := lev1
  parentOK := by decide

private def M2 : Fin 11 → ℕ := ![1072,1092,138,276,521,577,162,324,648,304,3]
private def par2 : Fin 11 → Fin 11 := ![10,10,1,4,0,0,1,2,3,4,10]
private def lev2 : Fin 11 → ℕ := ![1,1,2,3,2,2,2,3,4,3,0]
def p2 : Kit where
  size := 11
  port := 10
  bit := fun a b => (M2 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par2
  level := lev2
  parentOK := by decide

private def M3 : Fin 13 → ℕ := ![4192,4228,266,532,1064,2065,2177,322,644,1288,2576,1120,3]
private def par3 : Fin 13 → Fin 13 := ![12,12,1,2,5,0,0,1,2,3,4,5,12]
private def lev3 : Fin 13 → ℕ := ![1,1,2,3,3,2,2,2,3,4,4,3,0]
def p3 : Kit where
  size := 13
  port := 12
  bit := fun a b => (M3 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par3
  level := lev3
  parentOK := by decide

private def M4 : Fin 15 → ℕ := ![16576,16644,522,1044,2088,4176,8225,8449,642,1284,2568,5136,10272,4288,3]
private def par4 : Fin 15 → Fin 15 := ![14,14,1,2,5,6,0,0,1,2,3,4,5,6,14]
private def lev4 : Fin 15 → ℕ := ![1,1,2,3,4,3,2,2,2,3,4,5,4,3,0]
def p4 : Kit where
  size := 15
  port := 14
  bit := fun a b => (M4 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par4
  level := lev4
  parentOK := by decide

private def M5 : Fin 17 → ℕ := ![65920,66052,1034,2068,4136,8272,16544,32833,33281,1282,2564,5128,10256,20512,41024,16768,3]
private def par5 : Fin 17 → Fin 17 := ![16,16,1,2,3,6,7,0,0,1,2,3,4,5,6,7,16]
private def lev5 : Fin 17 → ℕ := ![1,1,2,3,4,4,3,2,2,2,3,4,5,5,4,3,0]
def p5 : Kit where
  size := 17
  port := 16
  bit := fun a b => (M5 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par5
  level := lev5
  parentOK := by decide

private def M6 : Fin 19 → ℕ := ![262912,263172,2058,4116,8232,16464,32928,65856,131201,132097,2562,5124,10248,20496,40992,81984,163968,66304,3]
private def par6 : Fin 19 → Fin 19 := ![18,18,1,2,3,6,7,8,0,0,1,2,3,4,5,6,7,8,18]
private def lev6 : Fin 19 → ℕ := ![1,1,2,3,4,5,4,3,2,2,2,3,4,5,6,5,4,3,0]
def p6 : Kit where
  size := 19
  port := 18
  bit := fun a b => (M6 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par6
  level := lev6
  parentOK := by decide

private def M7 : Fin 21 → ℕ := ![1050112,1050628,4106,8212,16424,32848,65696,131392,262784,524545,526337,5122,10244,20488,40976,81952,163904,327808,655616,263680,3]
private def par7 : Fin 21 → Fin 21 := ![20,20,1,2,3,4,7,8,9,0,0,1,2,3,4,5,6,7,8,9,20]
private def lev7 : Fin 21 → ℕ := ![1,1,2,3,4,5,5,4,3,2,2,2,3,4,5,6,6,5,4,3,0]
def p7 : Kit where
  size := 21
  port := 20
  bit := fun a b => (M7 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par7
  level := lev7
  parentOK := by decide

private def M8 : Fin 23 → ℕ := ![4197376,4198404,8202,16404,32808,65616,131232,262464,524928,1049856,2097665,2101249,10242,20484,40968,81936,163872,327744,655488,1310976,2621952,1051648,3]
private def par8 : Fin 23 → Fin 23 := ![22,22,1,2,3,4,7,8,9,10,0,0,1,2,3,4,5,6,7,8,9,10,22]
private def lev8 : Fin 23 → ℕ := ![1,1,2,3,4,5,6,5,4,3,2,2,2,3,4,5,6,7,6,5,4,3,0]
def p8 : Kit where
  size := 23
  port := 22
  bit := fun a b => (M8 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par8
  level := lev8
  parentOK := by decide

private def M9 : Fin 25 → ℕ := ![16783360,16785412,16394,32788,65576,131152,262304,524608,1049216,2098432,4196864,8389633,8396801,20482,40964,81928,163856,327712,655424,1310848,2621696,5243392,10486784,4200448,3]
private def par9 : Fin 25 → Fin 25 := ![24,24,1,2,3,4,5,8,9,10,11,0,0,1,2,3,4,5,6,7,8,9,10,11,24]
private def lev9 : Fin 25 → ℕ := ![1,1,2,3,4,5,6,6,5,4,3,2,2,2,3,4,5,6,7,7,6,5,4,3,0]
def p9 : Kit where
  size := 25
  port := 24
  bit := fun a b => (M9 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par9
  level := lev9
  parentOK := by decide

private def M10 : Fin 27 → ℕ := ![67121152,67125252,32778,65556,131112,262224,524448,1048896,2097792,4195584,8391168,16782336,33556481,33570817,40962,81924,163848,327696,655392,1310784,2621568,5243136,10486272,20972544,41945088,16789504,3]
private def par10 : Fin 27 → Fin 27 := ![26,26,1,2,3,4,5,8,9,10,11,12,0,0,1,2,3,4,5,6,7,8,9,10,11,12,26]
private def lev10 : Fin 27 → ℕ := ![1,1,2,3,4,5,6,7,6,5,4,3,2,2,2,3,4,5,6,7,8,7,6,5,4,3,0]
def p10 : Kit where
  size := 27
  port := 26
  bit := fun a b => (M10 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par10
  level := lev10
  parentOK := by decide

private def M11 : Fin 29 → ℕ := ![268460032,268468228,65546,131092,262184,524368,1048736,2097472,4194944,8389888,16779776,33559552,67119104,134221825,134250497,81922,163844,327688,655376,1310752,2621504,5243008,10486016,20972032,41944064,83888128,167776256,67133440,3]
private def par11 : Fin 29 → Fin 29 := ![28,28,1,2,3,4,5,6,9,10,11,12,13,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,28]
private def lev11 : Fin 29 → ℕ := ![1,1,2,3,4,5,6,7,7,6,5,4,3,2,2,2,3,4,5,6,7,8,8,7,6,5,4,3,0]
def p11 : Kit where
  size := 29
  port := 28
  bit := fun a b => (M11 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par11
  level := lev11
  parentOK := by decide

private def M12 : Fin 31 → ℕ := ![1073790976,1073807364,131082,262164,524328,1048656,2097312,4194624,8389248,16778496,33556992,67113984,134227968,268455936,536879105,536936449,163842,327684,655368,1310736,2621472,5242944,10485888,20971776,41943552,83887104,167774208,335548416,671096832,268484608,3]
private def par12 : Fin 31 → Fin 31 := ![30,30,1,2,3,4,5,6,9,10,11,12,13,14,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,30]
private def lev12 : Fin 31 → ℕ := ![1,1,2,3,4,5,6,7,8,7,6,5,4,3,2,2,2,3,4,5,6,7,8,9,8,7,6,5,4,3,0]
def p12 : Kit where
  size := 31
  port := 30
  bit := fun a b => (M12 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par12
  level := lev12
  parentOK := by decide

private def M13 : Fin 33 → ℕ := ![4295065600,4295098372,262154,524308,1048616,2097232,4194464,8388928,16777856,33555712,67111424,134222848,268445696,536891392,1073782784,2147500033,2147614721,327682,655364,1310728,2621456,5242912,10485824,20971648,41943296,83886592,167773184,335546368,671092736,1342185472,2684370944,1073840128,3]
private def par13 : Fin 33 → Fin 33 := ![32,32,1,2,3,4,5,6,7,10,11,12,13,14,15,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32]
private def lev13 : Fin 33 → ℕ := ![1,1,2,3,4,5,6,7,8,8,7,6,5,4,3,2,2,2,3,4,5,6,7,8,9,9,8,7,6,5,4,3,0]
def p13 : Kit where
  size := 33
  port := 32
  bit := fun a b => (M13 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par13
  level := lev13
  parentOK := by decide

private def M14 : Fin 35 → ℕ := ![17180065792,17180131332,524298,1048596,2097192,4194384,8388768,16777536,33555072,67110144,134220288,268440576,536881152,1073762304,2147524608,4295049216,8589967361,8590196737,655362,1310724,2621448,5242896,10485792,20971584,41943168,83886336,167772672,335545344,671090688,1342181376,2684362752,5368725504,10737451008,4295163904,3]
private def par14 : Fin 35 → Fin 35 := ![34,34,1,2,3,4,5,6,7,10,11,12,13,14,15,16,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,34]
private def lev14 : Fin 35 → ℕ := ![1,1,2,3,4,5,6,7,8,9,8,7,6,5,4,3,2,2,2,3,4,5,6,7,8,9,10,9,8,7,6,5,4,3,0]
def p14 : Kit where
  size := 35
  port := 34
  bit := fun a b => (M14 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par14
  level := lev14
  parentOK := by decide

private def M15 : Fin 37 → ℕ := ![68719869952,68720001028,1048586,2097172,4194344,8388688,16777376,33554752,67109504,134219008,268438016,536876032,1073752064,2147504128,4295008256,8590016512,17180033024,34359803905,34360262657,1310722,2621444,5242888,10485776,20971552,41943104,83886208,167772416,335544832,671089664,1342179328,2684358656,5368717312,10737434624,21474869248,42949738496,17180262400,3]
private def par15 : Fin 37 → Fin 37 := ![36,36,1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,36]
private def lev15 : Fin 37 → ℕ := ![1,1,2,3,4,5,6,7,8,9,9,8,7,6,5,4,3,2,2,2,3,4,5,6,7,8,9,10,10,9,8,7,6,5,4,3,0]
def p15 : Kit where
  size := 37
  port := 36
  bit := fun a b => (M15 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par15
  level := lev15
  parentOK := by decide

def atOffset (i : Fin 16) : Kit := (![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15]) i

theorem size_offset (i : Fin 16) : (atOffset i).size=7+2*i.val := by
  fin_cases i <;> decide

#print axioms p0
#print axioms p1
#print axioms p11
#print axioms p15
#print axioms size_offset
end Prisms
end CubicAttachment
