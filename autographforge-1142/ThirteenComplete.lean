import ThirteenRup0Covered
import ThirteenRup1Covered
import ThirteenRup2Covered
import NineParityExclude
import ThirteenDrawings
import ThirteenDistinct

/-! Exact thirteen-vertex classification for the planar one-exit degree profile. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph Normalize
set_option maxHeartbeats 6000000

theorem finite_classification (H : SimpleGraph V) [DecidableRel H.Adj]
    (port : PortAnchored H) (degree : DegreeAnchored H) (tri : TriFree H) :
    ∃ k : Fin 163, Nonempty (H ≃g catalog k) := by
  obtain ⟨i,P,p12,p0,p1,K⟩ := fixed_labels H port degree tri
  let J := SimpleGraph.Iso.comap P H
  let H₁ := H.comap P
  obtain ⟨Q,q12,q0,q1,F,S⟩ := sort_keys H₁ i K
  let H₂ := H₁.comap Q
  let E := SimpleGraph.Iso.comap Q H₁
  have po₁ := pullback_port H port P p12 p0 p1
  have dg₁ := pullback_degree H degree P p12
  have po₂ := pullback_port H₁ po₁ Q q12 q0 q1
  have dg₂ := pullback_degree H₁ dg₁ Q q12
  have tri₂ : TriFree H₂ := fun a b c=>tri (P (Q a)) (P (Q b)) (P (Q c))
  have C : ∃ k : Fin 163,Nonempty (H₂ ≃g catalog k) := by
    fin_cases i
    · exact R0.covered H₂ F po₂ dg₂ tri₂ S
    · exact R1.covered H₂ F po₂ dg₂ tri₂ S
    · exact R2.covered H₂ F po₂ dg₂ tri₂ S
  obtain ⟨k,⟨I⟩⟩ := C
  exact ⟨k,⟨J.symm.trans (E.symm.trans I)⟩⟩

theorem thirteen_planar_classification {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (size : Fintype.card W=13)
    (hdeg : ∃ port : W,∀ x,H.degree x=if x=port then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    ∃ m : Model, Nonempty (H ≃g model m) := by
  obtain ⟨port,deg⟩ := hdeg
  obtain ⟨E,E12,ep,ed⟩ := Normalize.normalize H size deg
  let I : H.comap E ≃g H := SimpleGraph.Iso.comap E H
  obtain ⟨k,⟨F⟩⟩ := finite_classification (H.comap E) ep ed (fun a b c=>tri (E a) (E b) (E c))
  have p := NinePort.drawing_of_embedding plane (SimpleGraph.Iso.toEmbedding (F.symm.trans I))
  obtain ⟨m,⟨J⟩⟩ := catalog_positive k p
  exact ⟨m,⟨I.symm.trans (F.trans J)⟩⟩


theorem thirteen_planar_exact_models {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (size : Fintype.card W=13)
    (hdeg : ∃ port : W,∀ x,H.degree x=if x=port then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    PlanarTheorem.HasIndependentEdgeDrawing H ↔
      ∃! m : Model, Nonempty (H ≃g model m) := by
  constructor
  · intro plane
    obtain ⟨m,⟨F⟩⟩ := thirteen_planar_classification H size hdeg tri plane
    refine ⟨m,⟨F⟩,?_⟩
    rintro j ⟨J⟩
    by_contra ne
    exact (different_models ne).false (J.symm.trans F)
  · rintro ⟨m,⟨I⟩,_⟩
    exact NinePort.drawing_of_embedding (model_planar m) I.toEmbedding

#print axioms thirteen_planar_classification
#print axioms thirteen_planar_exact_models
end CubicAttachment.ThirteenPort
