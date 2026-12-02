import BridgeShoreRoot
import BridgeShoreGenericGlue
import FifteenBridgeWitness

/-! A rooted isomorphism on each shore determines the whole bridge splice. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph

abbrev L := Fin Prisms.p1.size
abbrev R := SixTwoExit.V
abbrev W := FifteenBridge.V

private def leftSlot (x : L) : W := ⟨x.val+6,by
  have h := x.isLt
  change x.val<9 at h
  omega⟩

private def rightSlot : R→W := ![4,0,1,2,3,5]
private def slot : Sum L R→W := Sum.elim leftSlot rightSlot
private theorem slot_inj : Function.Injective slot := by decide
private theorem slot_surj : Function.Surjective slot := by decide
private noncomputable def slots : Sum L R ≃ W :=
  Equiv.ofBijective slot ⟨slot_inj,slot_surj⟩

private theorem left_edges : ∀ a b : L,
    FifteenBridge.G.Adj (leftSlot a) (leftSlot b)↔Prisms.p1.G.Adj a b := by decide
private theorem right_edges : ∀ a b : R,
    FifteenBridge.G.Adj (rightSlot a) (rightSlot b)↔(SixTwoExit.model 62).Adj a b := by decide
private theorem across_edges : ∀ (a : L) (b : R),
    FifteenBridge.G.Adj (leftSlot a) (rightSlot b)↔a=Prisms.p1.port∧b=4 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem gluing_from_rooted_shores {A : Finset V} (S : Split G A)
    (F : G.induce (S.B : Set V) ≃g Prisms.p1.G)
    (E : G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62)
    (fa : F ⟨S.a,S.aB⟩=Prisms.p1.port) (eb : E ⟨S.b,S.bRest⟩=4) :
    Nonempty (G.induce (A : Set V) ≃g FifteenBridge.G) := by
  exact generic_gluing G S Prisms.p1.G (SixTwoExit.model 62) FifteenBridge.G
    Prisms.p1.port 4 F E fa eb slots leftSlot rightSlot
    (fun _=>rfl) (fun _=>rfl) left_edges right_edges across_edges

#print axioms gluing_from_rooted_shores
end CubicAttachment.BridgeShore
