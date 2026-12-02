import NinePortNormalize
import NineParityExclude
import NineFixedCert0
import NineFixedCert1
import NineFixedCert2
import ExtremalPlanar

/-! The pendant pieces in the planar equality class are all subdivided cubes. -/
namespace CubicAttachment.NinePort
open Finset SimpleGraph PlanarTheorem

theorem finite_classification (H : SimpleGraph V) [DecidableRel H.Adj]
    (port : PortAnchored H) (degree : DegreeAnchored H)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    ∃ c : Fin 4, Nonempty (H ≃g model c) := by
  by_contra no
  obtain ⟨i,P,p8,p0,p1,K⟩ := fixed_labels H port degree tri
  let J := SimpleGraph.Iso.comap P H
  have n' : ¬∃ c : Fin 4, Nonempty (H.comap P ≃g model c) := by
    rintro ⟨c,⟨F⟩⟩
    exact no ⟨c,⟨J.symm.trans F⟩⟩
  have f := satisfies_fixed (H.comap P) i K (pullback_port H port P p8 p0 p1)
    (pullback_degree H degree P p8) (fun a b c=>tri (P a) (P b) (P c)) n'
  fin_cases i
  · exact FixedCert0.contradiction_at _ f
  · exact FixedCert1.contradiction_at _ f
  · exact FixedCert2.contradiction_at _ f

theorem nine_planar_cube {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (size : Fintype.card W=9)
    (hdeg : ∃ port : W,∀ x,H.degree x=if x=port then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : HasIndependentEdgeDrawing H) :
    Nonempty (H ≃g Prisms.p1.G) := by
  obtain ⟨port,deg⟩ := hdeg
  obtain ⟨E,E8,ep,ed⟩ := normalize H size deg
  let I : H.comap E ≃g H := SimpleGraph.Iso.comap E H
  obtain ⟨c,⟨F⟩⟩ := finite_classification (H.comap E) ep ed (fun a b c=>tri (E a) (E b) (E c))
  have p := drawing_of_embedding plane (SimpleGraph.Iso.toEmbedding (F.symm.trans I))
  have hc : c=1 := only_cube c p
  subst c
  exact ⟨I.symm.trans (F.trans cubeIso)⟩

open CubicOddDeficiency CubicLocalCut CubicExtremalCut

theorem extremal_piece_is_cube {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (degree : ∀ x,H.degree x=3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : HasIndependentEdgeDrawing H)
    {m : ℕ} {S : Set W} (shape : Shape H m S)
    (c : CC H S) (nine : (region H S c).card=9) :
    Nonempty (H.induce ((region H S c) : Set W) ≃g Prisms.p1.G) := by
  have fork := shape.pieces c
  have cross : crossing H (region H S c)=1 := by
    rcases fork with ⟨a,_⟩|⟨_,r⟩
    · omega
    · exact r
  let A := region H S c
  apply nine_planar_cube (H.induce (A : Set W))
  · exact (Fintype.card_coe A).trans nine
  · exact one_edge_degree_profile H degree cross
  · intro a b c
    exact tri a.val b.val c.val
  · exact drawing_of_embedding plane (SimpleGraph.Embedding.induce (A : Set W))

#print axioms finite_classification
#print axioms nine_planar_cube
#print axioms extremal_piece_is_cube
end CubicAttachment.NinePort
