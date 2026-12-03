import GlobalBridgeMinimum
import AttachmentDrawing
import PlanarTheorem
import CubicLocalCut

/-! The two minimum zero-bridge witnesses. -/
namespace CubicAttachment.BridgeWeight.ZeroBridge.Bipartite
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Z := Fin 6
private def ambMasks : Z→ℕ := ![56,56,56,7,7,7]
private def ambParent : Z→Z := ![0,3,3,0,0,0]
private def ambLevel : Z→ℕ := ![0,2,2,1,1,1]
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

theorem bridge_free : ∀ e,¬ GlobalMarked ambient e := by
  intro e br
  have h : ({e} : Finset (Sym2 Z)).card=0+1 := card_singleton _
  have mark : ∀ f∈({e} : Finset (Sym2 Z)),GlobalMarked ambient f := by
    intro f hf
    obtain rfl := mem_singleton.mp hf
    exact br
  have z := global_unrestricted_min ambient ambient_cubic ambient_tri h mark
  simp only [Fintype.card_fin] at z
  omega

#print axioms bridge_free
end CubicAttachment.BridgeWeight.ZeroBridge.Bipartite
