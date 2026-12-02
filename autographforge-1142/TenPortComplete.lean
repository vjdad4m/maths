import TenPortCert0Final
import TenPortCert1Final
import TenPortCert2Final
import TenPortCert3Final
import TenPortRepMaps0
import TenPortRepMaps1
import TenPortRepMaps2
import TenPortRepMaps3
import TenPortGeometry
import NinePortComplete

/-! An exact census of ten-vertex triangle-free cores with two distinguished ports. -/
namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem normalized_exhaustive (H : SimpleGraph V) [DecidableRel H.Adj] (m : Profile)
    (lay : Layout H m) (deg : DegreeLayout H) (tri : TriFree H) (sorted : SortedKeys H m) :
    ∃ r : Model,Nonempty (H ≃g rep r) := by
  by_contra hn
  have noWords : ∀ w,Included m w→flags H≠wordFlags w := by
    intro w inc e
    have eq := anchored_flags_eq H m w lay e
    have list : ∃ r : Model,Nonempty (board m w ≃g rep r) := by
      fin_cases m
      · exact listed_iso0 w inc
      · exact listed_iso1 w inc
      · exact listed_iso2 w inc
      · exact listed_iso3 w inc
    rw [←eq] at list
    exact hn list
  have sat := origin_satisfied H m lay deg tri sorted noWords
  fin_cases m
  · exact Cert0.contradiction_at (assignment H) sat
  · exact Cert1.contradiction_at (assignment H) sat
  · exact Cert2.contradiction_at (assignment H) sat
  · exact Cert3.contradiction_at (assignment H) sat

theorem classify {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (size : Fintype.card W=10)
    {p q : W} (diff : p≠q)
    (deg : ∀ a,H.degree a=if a=p∨a=q then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    ∃ r : Model,Nonempty (H ≃g rep r) := by
  let P : V ≃ W := (finCongr size.symm).trans (Fintype.equivFin W).symm
  let I := H.comap P
  let F : I ≃g H := SimpleGraph.Iso.comap P H
  let a := P.symm p
  let b := P.symm q
  have ab : a≠b := fun e=>diff (P.symm.injective e)
  have da : I.degree a=2 := by
    rw [←F.degree_eq a]
    change H.degree (P (P.symm p))=2
    rw [P.apply_symm_apply,deg]
    simp
  have db : I.degree b=2 := by
    rw [←F.degree_eq b]
    change H.degree (P (P.symm q))=2
    rw [P.apply_symm_apply,deg]
    simp
  obtain ⟨m,Q,e8,e9,lay⟩ := normalize_two_ports I a b ab da db
    (fun x y z=>tri (P x) (P y) (P z))
  let J := I.comap Q
  obtain ⟨R,r8,r9,lay2,sorted⟩ := sort_keys J m lay
  let K := J.comap R
  let back : K ≃g H := (SimpleGraph.Iso.comap R J).trans ((SimpleGraph.Iso.comap Q I).trans F)
  have kb8 : back 8=p := by change P (Q (R 8))=p; rw [r8,e8]; exact P.apply_symm_apply p
  have kb9 : back 9=q := by change P (Q (R 9))=q; rw [r9,e9]; exact P.apply_symm_apply q
  have D : DegreeLayout K := by
    intro v
    rw [←back.degree_eq v,deg]
    simp only [←kb8,←kb9,back.injective.eq_iff]
  obtain ⟨r,⟨iso⟩⟩ := normalized_exhaustive K m lay2 D
    (fun x y z=>tri (P (Q (R x))) (P (Q (R y))) (P (Q (R z)))) sorted
  exact ⟨r,⟨back.symm.trans iso⟩⟩

theorem classify_planar {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (size : Fintype.card W=10)
    {p q : W} (diff : p≠q)
    (deg : ∀ a,H.degree a=if a=p∨a=q then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    ∃ r : PlanarModel,Nonempty (H ≃g rep (planarIndex r)) := by
  obtain ⟨r,⟨F⟩⟩ := classify H size diff deg tri
  obtain ⟨k,rfl⟩ := only_planar_indices r (NinePort.drawing_of_embedding plane F.symm.toEmbedding)
  exact ⟨k,⟨F⟩⟩

#print axioms normalized_exhaustive
#print axioms classify_planar
end CubicAttachment.TenTwoExit
