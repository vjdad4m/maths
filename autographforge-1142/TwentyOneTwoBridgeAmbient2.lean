import TwentyOneTwoBridgeModels
import AttachmentDrawing
import PlanarTheorem
import CubicLocalCut

/-! A connected cubic planar ambient graph attaining the twenty-one-vertex
bridge-bearing cut type in a one-exit induced piece. -/
namespace CubicAttachment.TwentyOneTwoBridge.W2
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Z := Fin 30
private def ambMasks : Z→ℕ := ![280,292,74,133,161,82,164,88,1048579,530432,548864,41472,82432,134144,267264,198656,299008,303104,212992,1050112,537395456,587202560,612368384,155189248,278921216,337641472,171966464,343932928,184549376,7340032]
private def ambParent : Z→Z := ![0,8,3,0,0,4,2,3,0,19,19,9,9,10,10,11,12,13,14,20,8,29,29,22,21,21,22,23,24,20]
private def ambLevel : Z→ℕ := ![0,2,2,1,1,2,3,2,1,4,4,5,5,5,5,6,6,6,6,3,2,4,4,5,5,5,5,6,6,3]
def ambBit (a b : Z) : Bool := (ambMasks a).testBit b.val

def ambient : SimpleGraph Z where
  Adj a b := ambBit a b=true
  symm := ⟨by have e : ∀ a b,ambBit a b=ambBit b a := by decide
              intro a b h; exact e a b ▸ h⟩
  loopless := ⟨by have e : ∀ a,ambBit a a=false := by decide
                  intro a h; rw [e a] at h; contradiction⟩
instance : DecidableRel ambient.Adj := fun a b => inferInstanceAs (Decidable (ambBit a b=true))

theorem ambient_cubic : ∀ w, ambient.degree w=3 := by decide
theorem ambient_tri : ∀ a b c,ambient.Adj a b → ambient.Adj a c → ¬ambient.Adj b c := by decide
private theorem parent_ok : ∀ a : Z,a≠0→ambient.Adj a (ambParent a) ∧ ambLevel (ambParent a)<ambLevel a := by decide
private theorem reach_zero (a : Z) : ambient.Reachable a 0 := by
  induction n : ambLevel a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases q : a=0
    · subst a; exact SimpleGraph.Reachable.rfl
    · obtain ⟨ad,lt⟩ := parent_ok a q
      exact ad.reachable.trans (ih _ (n ▸ lt) _ rfl)
theorem ambient_connected : ambient.Connected := by
  constructor
  intro a b
  exact (reach_zero a).trans (reach_zero b).symm

private def ambCoords : Z→ℤ×ℤ := ![(0, 0),(-511, 6145),(-385, 6527),(-256, 6528),(1, 7169),(-768, 6400),(-639, 6400),(-127, 6785),(-639, 6015),(-768, 767),(-1152, 3200),(-2177, 2176),(-1409, 1793),(-1791, 2560),(-1279, 2176),(-1919, 2049),(-1664, 1920),(-1663, 2305),(-1537, 2048),(-1023, 3328),(-897, 5760),(-1153, 3457),(-1408, 5248),(-2176, 4479),(-1920, 4225),(-1664, 4736),(-1535, 4864),(-1919, 4607),(-1793, 4480),(-1279, 5376)]
private def ambEnds : Fin 45→Z×Z := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 20),(9, 11),(9, 12),(9, 19),(10, 13),(10, 14),(10, 19),(11, 13),(11, 15),(12, 14),(12, 16),(13, 17),(14, 18),(15, 16),(15, 17),(16, 18),(17, 18),(19, 20),(20, 29),(21, 24),(21, 25),(21, 29),(22, 23),(22, 26),(22, 29),(23, 24),(23, 27),(24, 28),(25, 26),(25, 28),(26, 27),(27, 28)]
private def findEnd (a b : Z) : Fin 45 :=
  ((List.finRange 45).find? fun i=>ambEnds i==(a,b) || ambEnds i==(b,a)).getD 0
private theorem endsOK : ∀ a b : Z,ambBit a b=true →
    ambEnds (findEnd a b)=(a,b) ∨ ambEnds (findEnd a b)=(b,a) := by decide
private theorem coversAmb (a b : Z) (ab : ambient.Adj a b) :
    ∃ e,ambEnds e=(a,b)∨ambEnds e=(b,a) := ⟨findEnd a b,endsOK a b ab⟩
private theorem ambDistinct : ∀ i,(ambEnds i).1≠(ambEnds i).2 := by decide
private theorem ambUnique : Function.Injective (ends ambEnds) := by decide
private theorem ambNondeg : ∀ i a,a∉ends ambEnds i → zDet ambCoords (ambEnds i).1 (ambEnds i).2 a≠0 := by decide
private theorem ambSep : ∀ i j,Disjoint (ends ambEnds i) (ends ambEnds j) →
    ZSide ambCoords ambEnds i j ∨ ZSide ambCoords ambEnds j i := by decide
private theorem ambInj : Function.Injective ambCoords := by decide

theorem ambient_planar : PlanarTheorem.HasIndependentEdgeDrawing ambient :=
  ⟨pos ambCoords,drawingOfInteger ambient ambCoords ambEnds coversAmb ambDistinct ambUnique ambNondeg ambSep ambInj⟩

def piece : Finset Z := univ.filter (fun v=>v.val<21)
theorem piece_size : piece.card=21 := by decide
theorem piece_single_exit : crossing ambient piece=1 := by decide

private def inside (a : W) : (piece : Set Z) := ⟨⟨a.val,by omega⟩,by simp [piece,a.isLt]⟩

private def insideEquiv : W ≃ (piece : Set Z) where
  toFun := inside
  invFun x := ⟨x.val.val,by simpa [piece] using x.property⟩
  left_inv a := Fin.ext rfl
  right_inv a := Subtype.ext (Fin.ext rfl)

private theorem same_internal_edges : ∀ a b : W,
    ambient.Adj (inside a).val (inside b).val ↔ (model 2).Adj a b := by decide

def piece_iso : model 2 ≃g ambient.induce (piece : Set Z) where
  toEquiv := insideEquiv
  map_rel_iff' := same_internal_edges _ _


#print axioms ambient_planar
#print axioms ambient_connected
#print axioms piece_single_exit
#print axioms piece_iso
end CubicAttachment.TwentyOneTwoBridge.W2
