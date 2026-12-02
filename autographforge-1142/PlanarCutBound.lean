import SevenNormalization
import CubicSharpUniversal

/-! The seven-vertex component is not just bounded by a counting argument:
its induced graph is the unique subdivision of a single edge of K_{3,3}. -/
namespace CubicAttachment
namespace PlanarCutBound
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem seven_cut_subdivision (deg : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {s : Finset V} (hs : s.card=7) (hc : CubicLocalCut.crossing G s=1) :
    Nonempty (Prisms.p0.G ↪g G) := by
  let H := G.induce (s : Set V)
  have size : Fintype.card s=7 := (Fintype.card_coe s).trans hs
  have hp := CubicLocalCut.one_edge_degree_profile G deg hc
  obtain ⟨eqv⟩ := SevenBranch.normalize_seven H size (fun u v w=>tri u.val v.val w.val) hp
  exact ⟨eqv.symm.toEmbedding.trans (SimpleGraph.Embedding.induce (s : Set V))⟩

/-- All the matching and cut arguments are checked. The planarity implication
is isolated as the exclusion of the explicit subdivided K_{3,3} graph. -/
theorem sharp_no_k33_subdivision
    (deg : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (excluded : IsEmpty (Prisms.p0.G ↪g G)) :
    ∃ E : Family V,EdgeCover G E ∧
      E.card≤Fintype.card V/2+(Fintype.card V+2)/30 := by
  apply CubicSharpUniversal.sharp_bound_if_no_seven G deg conn tri
  intro s hs hc
  obtain ⟨embed⟩ := seven_cut_subdivision G deg tri hs hc
  exact excluded.false embed

#print axioms seven_cut_subdivision
#print axioms sharp_no_k33_subdivision
end PlanarCutBound
end CubicAttachment
