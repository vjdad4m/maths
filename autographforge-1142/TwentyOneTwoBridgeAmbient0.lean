import TwentyOneTwoBridgeModels
import AttachmentDrawing
import PlanarTheorem
import CubicLocalCut

/-! A connected cubic planar ambient graph attaining the twenty-one-vertex
bridge-bearing cut type in a one-exit induced piece. -/
namespace CubicAttachment.TwentyOneTwoBridge.W0
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Z := Fin 30
private def ambMasks : Z→ℕ := ![280,292,74,133,161,82,164,88,8195,7168,541184,25088,25088,6400,7168,458752,537952256,1605632,1605632,394240,458752,587202560,612368384,155189248,278921216,337641472,171966464,343932928,184549376,6356992]
private def ambParent : Z→Z := ![0,8,3,0,0,4,2,3,0,11,9,13,13,8,11,17,15,19,19,10,17,29,29,22,21,21,22,23,24,16]
private def ambLevel : Z→ℕ := ![0,2,2,1,1,2,3,2,1,4,5,3,3,2,4,8,9,7,7,6,8,11,11,12,12,12,12,13,13,10]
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

private def ambCoords : Z→ℤ×ℤ := ![(0, 0),(-513, 6143),(-385, 6528),(-257, 6529),(-1, 7168),(-768, 6401),(-640, 6400),(-127, 6783),(-641, 6017),(-3327, 3329),(-1409, 5121),(-769, 767),(-1023, 5632),(-896, 5761),(-1153, 5375),(-3200, 3327),(-2049, 4353),(-1280, 1409),(-1663, 4864),(-1535, 4993),(-1792, 4609),(-1920, 2175),(-2303, 4095),(-2687, 3712),(-3073, 3328),(-2687, 3200),(-2431, 3073),(-2559, 3327),(-2945, 3329),(-2176, 4223)]
private def ambEnds : Fin 45→Z×Z := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 13),(9, 10),(9, 11),(9, 12),(10, 14),(10, 19),(11, 13),(11, 14),(12, 13),(12, 14),(15, 16),(15, 17),(15, 18),(16, 20),(16, 29),(17, 19),(17, 20),(18, 19),(18, 20),(21, 24),(21, 25),(21, 29),(22, 23),(22, 26),(22, 29),(23, 24),(23, 27),(24, 28),(25, 26),(25, 28),(26, 27),(27, 28)]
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
    ambient.Adj (inside a).val (inside b).val ↔ (model 0).Adj a b := by decide

def piece_iso : model 0 ≃g ambient.induce (piece : Set Z) where
  toEquiv := insideEquiv
  map_rel_iff' := same_internal_edges _ _


#print axioms ambient_planar
#print axioms ambient_connected
#print axioms piece_single_exit
#print axioms piece_iso
end CubicAttachment.TwentyOneTwoBridge.W0
