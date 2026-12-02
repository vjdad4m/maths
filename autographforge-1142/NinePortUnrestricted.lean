import NinePortComplete

/-! The four models in the nine-vertex census without planarity. -/
namespace CubicAttachment.NinePort
open Finset SimpleGraph CubicLocalCut

theorem nine_unrestricted {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (size : Fintype.card W=9)
    {p : W} (deg : ∀ a,H.degree a=if a=p then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    ∃ c : Fin 4, ∃ F : H ≃g model c, F p=8 := by
  obtain ⟨E,E8,ep,ed⟩ := normalize H size deg
  let I : H.comap E ≃g H := SimpleGraph.Iso.comap E H
  obtain ⟨c,⟨F⟩⟩ := finite_classification (H.comap E) ep ed (fun a b d=>tri (E a) (E b) (E d))
  refine ⟨c,I.symm.trans F,?_⟩
  have P : I.symm p=8 := by
    apply I.injective
    rw [I.apply_symm_apply]
    exact E8.symm
  have repDeg : ∀ a : V,(model c).degree a=if a=8 then 2 else 3 := by fin_cases c <;> decide
  change F (I.symm p)=8
  rw [P]
  have d := F.degree_eq (8:V)
  change (model c).degree (F 8)=(H.comap E).degree 8 at d
  rw [ed,repDeg] at d
  by_contra no
  simp [no] at d

#print axioms nine_unrestricted
end CubicAttachment.NinePort
