import DistinctShorePorts
import TenPortRooted

namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem ten_distinct_planar_shore {A : Finset V} (S : Split G A)
    (cub : ∀ x,G.degree x=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    (size : (A\S.B).card=10) (diff : S.b≠S.outer) :
    ∃ k : TenTwoExit.RootedModel,
      ∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g TenTwoExit.rep (TenTwoExit.rootedIndex k),
      E ⟨S.b,S.bRest⟩=TenTwoExit.rootedBridge k ∧
      E ⟨S.outer,S.portRest⟩=TenTwoExit.rootedExterior k := by
  let C := A\S.B
  let I := G.induce (C : Set V)
  let b : C := ⟨S.b,S.bRest⟩
  let p : C := ⟨S.outer,S.portRest⟩
  have ne : b≠p := fun e=>diff (congrArg Subtype.val e)
  apply TenTwoExit.classify_rooted I ((Fintype.card_coe C).trans size) ne
  · intro x
    change (G.induce ((A\S.B : Finset V) : Set V)).degree x=if x=b∨x=p then 2 else 3
    rw [distinct_ports_profile G S cub diff x]
    have E₁ : x.val=S.b ↔ x=b :=
      ⟨fun h=>Subtype.ext (show x.val=b.val from h),fun h=>congrArg (fun z : C=>z.val) h⟩
    have E₂ : x.val=S.outer ↔ x=p :=
      ⟨fun h=>Subtype.ext (show x.val=p.val from h),fun h=>congrArg (fun z : C=>z.val) h⟩
    exact if_congr (or_congr E₁ E₂) rfl rfl
  · exact fun a b c=>tri a.val b.val c.val
  · exact NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (C : Set V))

#print axioms ten_distinct_planar_shore
end CubicAttachment.BridgeShore
