import ElevenGeometry
import ElevenDistinct
import ElevenCert0CompactFinal
import ElevenCert1
import ElevenCert2
import ExtremalCycle32

/-! All eleven-vertex pendant pieces in the planar equality theorem. -/
namespace CubicAttachment.ElevenPort
open Finset SimpleGraph Std.Sat CubicLocalCut CubicOddDeficiency CubicExtremalCut
open CubicCutQuotient MatchingTotal SharpCoverTranslation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

theorem finite_classification (H : SimpleGraph V) [DecidableRel H.Adj]
    (port : PortAnchored H) (degree : DegreeAnchored H) (tri : TriFree H) :
    ∃ c : Model,Nonempty (H ≃g model c) := by
  by_contra no
  obtain ⟨i,P,p10,p0,p1,K⟩ := fixed_labels H port degree tri
  let J := SimpleGraph.Iso.comap P H
  let H₁ := H.comap P
  obtain ⟨Q,q10,q0,q1,F,S⟩ := sort_keys H₁ i K
  let H₂ := H₁.comap Q
  let E := SimpleGraph.Iso.comap Q H₁
  have n' : ¬∃ c : Model,Nonempty (H₂ ≃g model c) := by
    rintro ⟨c,⟨F⟩⟩
    exact no ⟨c,⟨J.symm.trans (E.symm.trans F)⟩⟩
  have po₁ := pullback_port H port P p10 p0 p1
  have dg₁ := pullback_degree H degree P p10
  have po₂ := pullback_port H₁ po₁ Q q10 q0 q1
  have dg₂ := pullback_degree H₁ dg₁ Q q10
  have tri₂ : TriFree H₂ := fun a b c=>tri (P (Q a)) (P (Q b)) (P (Q c))
  have C := origin_satisfied H₂ i F po₂ dg₂ tri₂ S n'
  fin_cases i
  · exact Cert0Split.contradiction_at (assignment H₂) C
  · exact Cert1.contradiction_at (assignment H₂) C
  · exact Cert2.contradiction_at (assignment H₂) C

theorem eleven_planar_classification {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (size : Fintype.card W=11)
    (hdeg : ∃ port : W,∀ x,H.degree x=if x=port then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    ∃ m : Model, Distinguished m ∧ Nonempty (H ≃g model m) := by
  obtain ⟨port,deg⟩ := hdeg
  obtain ⟨E,E10,ep,ed⟩ := normalize H size deg
  let I : H.comap E ≃g H := SimpleGraph.Iso.comap E H
  obtain ⟨m,⟨F⟩⟩ := finite_classification (H.comap E) ep ed (fun a b c=>tri (E a) (E b) (E c))
  have p := NinePort.drawing_of_embedding plane (SimpleGraph.Iso.toEmbedding (F.symm.trans I))
  exact ⟨m,only_three m p,⟨I.symm.trans F⟩⟩

theorem eleven_piece_on_single_edge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v,H.degree v=3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H)
    {A : Finset W} (size : A.card=11) (cross : crossing H A=1) :
    ∃ m : Model,Distinguished m ∧ Nonempty (H.induce (A : Set W) ≃g model m) := by
  apply eleven_planar_classification (H.induce (A : Set W))
  · exact (Fintype.card_coe A).trans size
  · exact one_edge_degree_profile H hdeg cross
  · intro a b d
    exact tri a.val b.val d.val
  · exact NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (A : Set W))

theorem shape30_eleven_pieces {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v,H.degree v=3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H)
    {S : Set W} {m : ℕ} (shape : Shape30 H m S) (c : CC H S)
    (eleven : (region H S c).card=11) :
    ∃ j : Model,Distinguished j ∧ Nonempty (H.induce ((region H S c) : Set W) ≃g model j) := by
  apply eleven_piece_on_single_edge H hdeg tri plane eleven
  rcases shape.pieces c with ⟨a,_⟩|⟨_,r⟩
  · omega
  · exact r

theorem shape32_eleven_pieces {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v,H.degree v=3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H)
    {S : Set W} {m : ℕ} (shape : Shape32 H m S) (c : CC H S)
    (eleven : (region H S c).card=11) :
    ∃ j : Model,Distinguished j ∧ Nonempty (H.induce ((region H S c) : Set W) ≃g model j) := by
  apply eleven_piece_on_single_edge H hdeg tri plane eleven
  rcases shape.pieces c with ⟨h|h,_⟩|⟨_,r⟩
  · omega
  · omega
  · exact r

#print axioms eleven_planar_classification
#print axioms shape30_eleven_pieces
#print axioms shape32_eleven_pieces
end CubicAttachment.ElevenPort
