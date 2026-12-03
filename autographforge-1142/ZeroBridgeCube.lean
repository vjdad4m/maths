import GlobalBridgeMinimum
import AttachmentDrawing
import PlanarTheorem
import CubicLocalCut

/-! The two minimum zero-bridge witnesses. -/
namespace CubicAttachment.BridgeWeight.ZeroBridge.Cube
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Z := Fin 8
private def ambMasks : Z→ℕ := ![26,37,74,133,161,82,164,88]
private def ambParent : Z→Z := ![0,0,1,0,0,1,2,4]
private def ambLevel : Z→ℕ := ![0,1,2,1,1,2,3,2]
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

private def ambCoords : Z→ℤ×ℤ := ![(0, 0),(-1, 1536),(-127, 896),(-256, 513),(-768, 769),(-641, 897),(-511, 640),(-383, 512)]
private def ambEnds : Fin 12→Z×Z := ![(0, 1),(0, 3),(0, 4),(1, 2),(1, 5),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7)]
private def findEnd (a b : Z) : Fin 12 :=
  ((List.finRange 12).find? fun i=>ambEnds i==(a,b) || ambEnds i==(b,a)).getD 0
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

theorem bridge_free : ∀ e,¬ GlobalMarked ambient e := by
  intro e br
  have h : ({e} : Finset (Sym2 Z)).card=0+1 := card_singleton _
  have mark : ∀ f∈({e} : Finset (Sym2 Z)),GlobalMarked ambient f := by
    intro f hf
    obtain rfl := mem_singleton.mp hf
    exact br
  have z := global_planar_min ambient ambient_cubic ambient_tri ambient_planar h mark
  simp only [Fintype.card_fin] at z
  omega

#print axioms bridge_free
end CubicAttachment.BridgeWeight.ZeroBridge.Cube
