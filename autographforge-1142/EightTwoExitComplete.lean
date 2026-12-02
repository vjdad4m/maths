import EightTwoExitBoard
import EightTwoExitBinding
import EightTwoExitGeometry
import NinePortComplete

/-! Exactly two planar eight-vertex two-exit graph types with distinct exits. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

theorem has_anchoring (H : SimpleGraph V) [DecidableRel H.Adj] (d : ∃ o,H.degree o=3) :
    ∃ P : Equiv.Perm V, Anchored (H.comap P) := by
  obtain ⟨o,o3⟩ := d
  have nz : (H.neighborFinset o).card=3 := (H.card_neighborFinset_eq_degree o).trans o3
  obtain ⟨x,y,z,xy,xz,yz,nei⟩ := Finset.card_eq_three.mp nz
  have member (k : V) : H.Adj o k ↔ k=x∨k=y∨k=z := by
    rw [←H.mem_neighborFinset,nei]
    simp
  have ox : o≠x := ((member x).2 (by simp)).ne
  have oy : o≠y := ((member y).2 (by simp)).ne
  have oz : o≠z := ((member z).2 (by simp)).ne
  let f : Fin 4→V := ![0,1,2,3]
  let g : Fin 4→V := ![o,x,y,z]
  have fi : Function.Injective f := by decide +revert
  have gi : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [g,ne_comm]
  obtain ⟨P,hP⟩ := CubicAttachment.ThirteenPort.Normalize.perm_extends f g fi gi
  refine ⟨P,?_⟩
  intro i
  have p0 : P 0=o := hP 0
  have p1 : P 1=x := hP 1
  have p2 : P 2=y := hP 2
  have p3 : P 3=z := hP 3
  change H.Adj (P 0) (P i) ↔ _
  rw [p0,member,←p1,←p2,←p3]
  simp only [P.injective.eq_iff]

private theorem classify_V (H : SimpleGraph V) [DecidableRel H.Adj]
    (deg : ∀ a,H.degree a=2 ∨ H.degree a=3) (sumD : (∑ a,H.degree a)=22)
    (tri : TriFree H) (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    Nonempty (H ≃g model (rep 1)) ∨ Nonempty (H ≃g model (rep 4)) := by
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
  let Y : H ≃g model (rep s) := back.symm.trans (I.trans F)
  have mplane := NinePort.drawing_of_embedding plane Y.symm.toEmbedding
  fin_cases s
  · exact False.elim (excluded0 mplane)
  · exact Or.inl ⟨Y⟩
  · exact False.elim (excluded2 mplane)
  · exact False.elim (excluded3 mplane)
  · exact Or.inr ⟨Y⟩

theorem classify {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (size : Fintype.card W=8)
    (deg : ∀ a,H.degree a=2 ∨ H.degree a=3) (sumD : (∑ a,H.degree a)=22)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    Nonempty (H ≃g model (rep 1)) ∨ Nonempty (H ≃g model (rep 4)) := by
  let P : W ≃ V := (Fintype.equivFin W).trans (finCongr size)
  let Q := H.comap P.symm
  let F : Q ≃g H := SimpleGraph.Iso.comap P.symm H
  have hd (a : V) : Q.degree a=H.degree (F a) := (F.degree_eq a).symm
  have qs : (∑ a,Q.degree a)=22 := by
    simp only [hd]
    exact (F.toEquiv.sum_comp _).trans sumD
  have cp := NinePort.drawing_of_embedding plane F.toEmbedding
  rcases classify_V Q (fun a=>by rw [hd]; exact deg (F a)) qs
    (fun a b c=>tri (P.symm a) (P.symm b) (P.symm c)) cp with A|B
  · obtain ⟨A⟩ := A
    exact Or.inl ⟨F.symm.trans A⟩
  · obtain ⟨B⟩ := B
    exact Or.inr ⟨F.symm.trans B⟩

#print axioms classify
end CubicAttachment.EightTwoExit
