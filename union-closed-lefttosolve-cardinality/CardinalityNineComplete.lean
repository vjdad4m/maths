import CardinalityNineCompleteAtlas
import CardinalityNineNoSix

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- The cardinality-weighted union-closed inequality on a nine-point
ground set. After the low-rank reductions, the omission-core atlas
is closed by direct scores, lifting the eight-point theorem, or
kernel-checked weighted linear combinations. -/
theorem cardinalityWeighted_exact_nine
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let O := F.filter (fun A => A.card = 8)
  let E := F.filter (fun A => A.card = 7)
  by_cases e8 : O.card ≤ 1
  · exact cardinalityWeighted_nine_at_most_one_octic F U htop hU hsub hu e8
  by_cases e7 : 2 ≤ E.card
  swap
  · by_cases eq : E.card = 1
    · exact cardinalityWeighted_nine_exactly_one_seven F U htop hU hsub hu eq
    have e0 : E.card = 0 := by omega
    refine cardinalityWeighted_nine_no_seven F U htop hU hsub hu ?_
    intro A aF a7
    have m : A ∈ E := mem_filter.mpr ⟨aF,a7⟩
    rw [card_eq_zero.mp e0] at m
    exact notMem_empty _ m
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A ∈ F) (hn : A.Nonempty) : 3 ≤ A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  have o2 : 2 ≤ O.card := by omega
  by_cases pentic : ∃ P ∈ F, P.card = 5
  swap
  · exact cardinalityWeighted_nine_two_octics_no_five F U htop hU hsub hu hmin
      (fun A aF a5 => pentic ⟨A,aF,a5⟩) o2
  by_cases has : ∃ S ∈ F, S.card = 6
  swap
  · exact cardinalityWeighted_nine_no_six F U htop hU hsub hu (fun A aF a6 => has ⟨A,aF,a6⟩)
  obtain ⟨S,sF,s6⟩ := has
  obtain ⟨P,pF,p5⟩ := pentic
  obtain ⟨D⟩ := encode_nine_omission_shape F U htop hU hsub hu
  have more : 2 ≤ (D.shape.filter (fun a => a.1==1)).length := D.octicCount.symm ▸ o2
  have mem := omissionShapeBoards_complete D.shape D.size D.pos D.order more
  rcases complete_nine_shape_atlas _ mem with c|c|r
  · obtain ⟨w,_,eq⟩ := List.mem_map.mp c
    have board : ShapeCaseBoard D.shape := eq ▸ w.board
    exact solve_shapeCaseBoard F U hsub hu hmin D board e7 S P sF s6 pF p5
  · obtain ⟨k,check⟩ := cutShape_witness _ c
    exact cardinalityWeighted_nine_shape_cut F U htop hU hsub hu D _ D.known k check
  · obtain ⟨w,_,eq⟩ := List.mem_map.mp r
    have proof : ShapeUnsat D.shape 1 [] := eq ▸ w.proof
    have e5 : 1 ≤ (F.filter (fun A => A.card=5)).card :=
      card_pos.mpr ⟨P,mem_filter.mpr ⟨pF,p5⟩⟩
    have e6 : 1 ≤ (F.filter (fun A => A.card=6)).card :=
      card_pos.mpr ⟨S,mem_filter.mpr ⟨sF,s6⟩⟩
    exact cardinalityWeighted_shape_proof F U D hsub hu hmin 1 e5 e6 e7 proof

/-- MO 490051 for every family using at most nine points. -/
theorem cardinalityWeighted_nine (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 9) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  by_cases small : (F.biUnion id).card ≤ 8
  · exact cardinalityWeighted_eight F hne hu small
  have topIn (G : Finset (Finset V)) (sub : G ⊆ F) (gn : G.Nonempty) : G.biUnion id ∈ F := by
    induction G using Finset.induction_on with
    | empty => simp at gn
    | insert A G _ ih =>
      rw [biUnion_insert]
      by_cases e : G.Nonempty
      · exact hu _ (sub (mem_insert_self ..)) _ (ih ((subset_insert ..).trans sub) e)
      · have emptyG := not_nonempty_iff_eq_empty.mp e
        simpa [emptyG] using sub (mem_insert_self A G)
  obtain ⟨A,aF,_⟩ := hne
  exact cardinalityWeighted_exact_nine F (F.biUnion id) (topIn F Subset.rfl ⟨A,aF⟩)
    (by omega) (fun A aF => subset_biUnion_of_mem id aF) hu

#print axioms cardinalityWeighted_exact_nine
#print axioms cardinalityWeighted_nine
end UnionClosedBoundary
