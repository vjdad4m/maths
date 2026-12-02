import AttachmentKit
import Mathlib.Tactic.FinCases

namespace CubicAttachment
namespace SmallCubic
open Finset SimpleGraph
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

structure RegularKit where
  size : ℕ
  root : Fin size
  bit : Fin size → Fin size → Bool
  bsymm : ∀ a b,bit a b=true → bit b a=true
  bloop : ∀ a,bit a a=false
  btri : ∀ a b c,bit a b=true → bit a c=true → bit b c=false
  degreeOK : ∀ a, (univ.filter (fun b=>bit a b=true)).card=3
  parent : Fin size → Fin size
  level : Fin size → ℕ
  parentOK : ∀ a,a≠root → bit (parent a) a=true ∧ level (parent a)<level a

namespace RegularKit

def G (K : RegularKit) : SimpleGraph (Fin K.size) where
  Adj a b := K.bit a b=true
  symm := ⟨K.bsymm⟩
  loopless := ⟨fun a h=>by
    have e := K.bloop a
    change K.bit a a=true at h
    rw [h] at e
    contradiction⟩

instance (K : RegularKit) : DecidableRel K.G.Adj :=
  fun a b => inferInstanceAs (Decidable (K.bit a b=true))

theorem trianglefree (K : RegularKit) (a b c : Fin K.size) (h : K.G.Adj a b) (e : K.G.Adj a c) :
    ¬K.G.Adj b c := by
  intro u
  change K.bit b c=true at u
  have y := K.btri a b c h e
  rw [u] at y
  contradiction

theorem cubic (K : RegularKit) (v : Fin K.size) : K.G.degree v=3 := by
  rw [← card_neighborFinset_eq_degree]
  have e : K.G.neighborFinset v=univ.filter (fun b=>K.bit v b=true) := by
    ext x; simp only [K.G.mem_neighborFinset,mem_filter,mem_univ,true_and]; rfl
  rw [e]
  exact K.degreeOK v

theorem connected (K : RegularKit) : K.G.Connected := by
  have H (v : Fin K.size) : K.G.Reachable K.root v := by
    induction n : K.level v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases vv : v=K.root
      · subst v; exact .rfl
      · obtain ⟨e,lt⟩ := K.parentOK v vv
        have E : K.G.Adj (K.parent v) v := e
        exact (ih (K.level (K.parent v)) (n ▸ lt) _ rfl).trans E.reachable
  have : Nonempty (Fin K.size) := ⟨K.root⟩
  exact ⟨fun a b=>(H a).symm.trans (H b)⟩

end RegularKit

private def M0 : Fin 6 → ℕ := ![56,56,56,7,7,7]
private def par0 : Fin 6 → Fin 6 := ![0,3,3,0,0,0]
private def lev0 : Fin 6 → ℕ := ![0,2,2,1,1,1]
def p0 : RegularKit where
  size := 6
  root := 0
  bit := fun a b => (M0 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par0
  level := lev0
  parentOK := by decide

private def M1 : Fin 8 → ℕ := ![26,37,74,133,161,82,164,88]
private def par1 : Fin 8 → Fin 8 := ![0,0,1,0,0,1,2,3]
private def lev1 : Fin 8 → ℕ := ![0,1,2,1,1,2,3,2]
def p1 : RegularKit where
  size := 8
  root := 0
  bit := fun a b => (M1 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par1
  level := lev1
  parentOK := by decide

private def M2 : Fin 10 → ℕ := ![50,69,138,276,521,577,162,324,648,304]
private def par2 : Fin 10 → Fin 10 := ![0,0,1,4,0,0,1,2,3,4]
private def lev2 : Fin 10 → ℕ := ![0,1,2,2,1,1,2,3,3,2]
def p2 : RegularKit where
  size := 10
  root := 0
  bit := fun a b => (M2 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par2
  level := lev2
  parentOK := by decide

private def M3 : Fin 12 → ℕ := ![98,133,266,532,1064,2065,2177,322,644,1288,2576,1120]
private def par3 : Fin 12 → Fin 12 := ![0,0,1,2,5,0,0,1,2,3,4,5]
private def lev3 : Fin 12 → ℕ := ![0,1,2,3,2,1,1,2,3,4,3,2]
def p3 : RegularKit where
  size := 12
  root := 0
  bit := fun a b => (M3 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par3
  level := lev3
  parentOK := by decide

private def M4 : Fin 14 → ℕ := ![194,261,522,1044,2088,4176,8225,8449,642,1284,2568,5136,10272,4288]
private def par4 : Fin 14 → Fin 14 := ![0,0,1,2,5,6,0,0,1,2,3,4,5,6]
private def lev4 : Fin 14 → ℕ := ![0,1,2,3,3,2,1,1,2,3,4,4,3,2]
def p4 : RegularKit where
  size := 14
  root := 0
  bit := fun a b => (M4 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par4
  level := lev4
  parentOK := by decide

private def M5 : Fin 16 → ℕ := ![386,517,1034,2068,4136,8272,16544,32833,33281,1282,2564,5128,10256,20512,41024,16768]
private def par5 : Fin 16 → Fin 16 := ![0,0,1,2,3,6,7,0,0,1,2,3,4,5,6,7]
private def lev5 : Fin 16 → ℕ := ![0,1,2,3,4,3,2,1,1,2,3,4,5,4,3,2]
def p5 : RegularKit where
  size := 16
  root := 0
  bit := fun a b => (M5 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par5
  level := lev5
  parentOK := by decide

private def M6 : Fin 18 → ℕ := ![770,1029,2058,4116,8232,16464,32928,65856,131201,132097,2562,5124,10248,20496,40992,81984,163968,66304]
private def par6 : Fin 18 → Fin 18 := ![0,0,1,2,3,6,7,8,0,0,1,2,3,4,5,6,7,8]
private def lev6 : Fin 18 → ℕ := ![0,1,2,3,4,4,3,2,1,1,2,3,4,5,5,4,3,2]
def p6 : RegularKit where
  size := 18
  root := 0
  bit := fun a b => (M6 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par6
  level := lev6
  parentOK := by decide

private def M7 : Fin 20 → ℕ := ![1538,2053,4106,8212,16424,32848,65696,131392,262784,524545,526337,5122,10244,20488,40976,81952,163904,327808,655616,263680]
private def par7 : Fin 20 → Fin 20 := ![0,0,1,2,3,4,7,8,9,0,0,1,2,3,4,5,6,7,8,9]
private def lev7 : Fin 20 → ℕ := ![0,1,2,3,4,5,4,3,2,1,1,2,3,4,5,6,5,4,3,2]
def p7 : RegularKit where
  size := 20
  root := 0
  bit := fun a b => (M7 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par7
  level := lev7
  parentOK := by decide

private def M8 : Fin 22 → ℕ := ![3074,4101,8202,16404,32808,65616,131232,262464,524928,1049856,2097665,2101249,10242,20484,40968,81936,163872,327744,655488,1310976,2621952,1051648]
private def par8 : Fin 22 → Fin 22 := ![0,0,1,2,3,4,7,8,9,10,0,0,1,2,3,4,5,6,7,8,9,10]
private def lev8 : Fin 22 → ℕ := ![0,1,2,3,4,5,5,4,3,2,1,1,2,3,4,5,6,6,5,4,3,2]
def p8 : RegularKit where
  size := 22
  root := 0
  bit := fun a b => (M8 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par8
  level := lev8
  parentOK := by decide

private def M9 : Fin 24 → ℕ := ![6146,8197,16394,32788,65576,131152,262304,524608,1049216,2098432,4196864,8389633,8396801,20482,40964,81928,163856,327712,655424,1310848,2621696,5243392,10486784,4200448]
private def par9 : Fin 24 → Fin 24 := ![0,0,1,2,3,4,5,8,9,10,11,0,0,1,2,3,4,5,6,7,8,9,10,11]
private def lev9 : Fin 24 → ℕ := ![0,1,2,3,4,5,6,5,4,3,2,1,1,2,3,4,5,6,7,6,5,4,3,2]
def p9 : RegularKit where
  size := 24
  root := 0
  bit := fun a b => (M9 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par9
  level := lev9
  parentOK := by decide

private def M10 : Fin 26 → ℕ := ![12290,16389,32778,65556,131112,262224,524448,1048896,2097792,4195584,8391168,16782336,33556481,33570817,40962,81924,163848,327696,655392,1310784,2621568,5243136,10486272,20972544,41945088,16789504]
private def par10 : Fin 26 → Fin 26 := ![0,0,1,2,3,4,5,8,9,10,11,12,0,0,1,2,3,4,5,6,7,8,9,10,11,12]
private def lev10 : Fin 26 → ℕ := ![0,1,2,3,4,5,6,6,5,4,3,2,1,1,2,3,4,5,6,7,7,6,5,4,3,2]
def p10 : RegularKit where
  size := 26
  root := 0
  bit := fun a b => (M10 a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par10
  level := lev10
  parentOK := by decide

def atOffset (i : Fin 11) : RegularKit := (![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10]) i

theorem size_offset (i : Fin 11) : (atOffset i).size=6+2*i.val := by
  fin_cases i <;> decide

#print axioms p0
#print axioms p10
#print axioms size_offset
end SmallCubic
end CubicAttachment
