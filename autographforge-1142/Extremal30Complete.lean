import ExtremalCycle30
import NinePortComplete

/-! The exact cover size at the second order of each planar cubic block. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
open CubicCutQuotient CubicOddDeficiency CubicLocalCut CubicAttachment

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem complete_profile_at_30 (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m) :
    ((∃ E : Family V,EdgeCover G E ∧ E.card=16*m) ∧
       ∀ E : Family V,EdgeCover G E → 16*m≤E.card) ↔
    ∃ S : Set V, Shape30 G m S ∧
      (S.ncard=2*m → ∃ e∈(Collapse G (cutMap G S)).edgeSet,
          ((Collapse G (cutMap G S)).deleteEdges {e}).IsTree) ∧
      ∀ c : CC G S, (region G S c).card=9 →
        Nonempty (G.induce ((region G S c) : Set V) ≃g Prisms.p1.G) := by
  have E := characterized_at_30 G hG conn tri plane hm ord
  refine ⟨fun h=>?_,fun ⟨S,hs,_,_⟩=>E.mpr ⟨S,hs⟩⟩
  obtain ⟨S,hs⟩ := E.mp h
  refine ⟨S,hs,fun large=>(large_quotient_unicyclic G hG conn hm hs large).2,?_⟩
  intro c nine
  have cross : crossing G (region G S c)=1 := by
    rcases hs.pieces c with ⟨one,_⟩|⟨_,r⟩
    · omega
    · exact r
  let A := region G S c
  apply NinePort.nine_planar_cube (G.induce (A : Set V))
  · exact (Fintype.card_coe A).trans nine
  · exact one_edge_degree_profile G hG cross
  · intro a b d
    exact tri a.val b.val d.val
  · exact NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (A : Set V))

#print axioms complete_profile_at_30
end CubicExtremalCut
