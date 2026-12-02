import EightTwoExitComplete

/-! Drop planarity in the eight-vertex two-exit census. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

private theorem classify_unrestricted_V (H : SimpleGraph V) [DecidableRel H.Adj]
    (deg : ∀ a,H.degree a=2 ∨ H.degree a=3) (sumD : (∑ a,H.degree a)=22)
    (tri : TriFree H) :
    ∃ i : Fin 5,Nonempty (H ≃g model (rep i)) := by
  obtain ⟨p,hp⟩ : ∃ o,H.degree o=3 := by
    by_contra! h
    have B : (∑ a,H.degree a) ≤ ∑ _a : V,(2:ℕ) :=
      by
        apply sum_le_sum
        intro a _
        rcases deg a with t|t
        · omega
        · exact False.elim (h a t)
    rw [sumD] at B
    norm_num at B
  obtain ⟨P,anchor⟩ := has_anchoring H ⟨p,hp⟩
  let Q := H.comap P
  obtain ⟨R,anc,sorted⟩ := sort_keys Q anchor
  let J := Q.comap R
  let back : J ≃g H := (SimpleGraph.Iso.comap R Q).trans (SimpleGraph.Iso.comap P H)
  have tr : TriFree J := fun a b c=>tri (P (R a)) (P (R b)) (P (R c))
  have Jdeg (a : V) : J.degree a=H.degree (back a) := (back.degree_eq a).symm
  have jsum : (∑ a,J.degree a)=22 := by
    calc
      _ = ∑ a,H.degree (back a) := sum_congr rfl fun a _=>Jdeg a
      _ = _ := (back.toEquiv.sum_comp _).trans sumD
  have md := anchored_model J anc tr
  let w := encode J
  let I : J ≃g model w := {
    toEquiv := Equiv.refl _
    map_rel_iff' := by
      intro a b
      exact Iff.of_eq (congrArg (fun G : SimpleGraph V => G.Adj a b) md).symm }
  have mdg (a : V) : (model w).degree a=J.degree a := I.degree_eq a
  have K (a : V) : key (model w) a=key J a := by
    unfold key
    congr 1
    apply List.map_congr_left
    intro b _
    exact decide_eq_decide.mpr (I.map_rel_iff (a:=b) (b:=a))
  have cert : BoardOK w := by
    apply model_board_OK
    · intro a; rw [mdg,Jdeg]; exact deg (back a)
    · simpa only [mdg] using jsum
    · intro a b fa fb ab
      rw [K,K]
      exact sorted a b fa fb ab
    · exact md ▸ tr
  obtain ⟨s,⟨F⟩⟩ := board_words_isomorphism w (board_exhaustive w cert)
  exact ⟨s,⟨back.symm.trans (I.trans F)⟩⟩

theorem classify_unrestricted {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (size : Fintype.card W=8)
    (deg : ∀ a,H.degree a=2 ∨ H.degree a=3) (sumD : (∑ a,H.degree a)=22)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    :
    ∃ i : Fin 5,Nonempty (H ≃g model (rep i)) := by
  let P : W ≃ V := (Fintype.equivFin W).trans (finCongr size)
  let Q := H.comap P.symm
  let F : Q ≃g H := SimpleGraph.Iso.comap P.symm H
  have hd (a : V) : Q.degree a=H.degree (F a) := (F.degree_eq a).symm
  have qs : (∑ a,Q.degree a)=22 := by
    simp only [hd]
    exact (F.toEquiv.sum_comp _).trans sumD
  obtain ⟨i,⟨I⟩⟩ := classify_unrestricted_V Q (fun a=>by rw [hd]; exact deg (F a)) qs
    (fun a b c=>tri (P.symm a) (P.symm b) (P.symm c))
  exact ⟨i,⟨F.symm.trans I⟩⟩

#print axioms classify_unrestricted
end CubicAttachment.EightTwoExit
