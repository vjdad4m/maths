import ExactPathMatchingCover

open Finset SimpleGraph ClawFreeTree
open private matching_le_any_cover from ExactPathMatchingCover
open scoped Sym2 BigOperators

namespace TreeMatchingTotalBound
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem some_end (e : Sym2 V) : ∃ a : V,a∈e := by
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a,Sym2.mem_iff.mpr (Or.inl rfl)⟩

theorem bound_for_set (tree : G.IsTree) {S : Finset V}
    (td : CompleteCycle.TotalDominates G S) : 2*matchingNumber G+2≤3*S.card := by
  classical
  let I := G.edgeFinset.filter (fun e=>∀ a∈e,a∈S)
  let O := G.edgeFinset.filter (fun e=>∀ a∈e,a∉S)
  let U := univ\S
  have uc : U.card=Fintype.card V-S.card := card_sdiff_of_subset (subset_univ _)
  have hS (u : U) : ∃ v∈S,G.Adj u.val v := td u.val
  choose w ws wa using hS
  let edge (u : U) : Sym2 V := s(u.val,w u)
  have edge_inj : Function.Injective edge := by
    intro a b e
    obtain h|h := Sym2.eq_iff.mp e
    · exact Subtype.ext h.1
    · exact False.elim ((mem_sdiff.mp a.prop).2 (h.1.symm ▸ ws b))
  let X := (univ : Finset U).map ⟨edge,edge_inj⟩
  have xc : X.card=U.card := by simp [X]
  have xsub : X⊆G.edgeFinset := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact G.mem_edgeFinset.mpr (wa u)
  have mixed {x : Sym2 V} (hx : x∈X) : (∃ a∈x,a∈S) ∧ ∃ a∈x,a∉S := by
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact ⟨⟨w u,Sym2.mem_iff.mpr (Or.inr rfl),ws u⟩,
      u.val,Sym2.mem_iff.mpr (Or.inl rfl),(mem_sdiff.mp u.prop).2⟩
  have ix : Disjoint I X := by
    apply Finset.disjoint_left.mpr
    intro x hi hx
    obtain ⟨u,um,un⟩ := (mixed hx).2
    exact un ((mem_filter.mp hi).2 u um)
  have xo : Disjoint X O := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    obtain ⟨u,um,us⟩ := (mixed hx).1
    exact (mem_filter.mp ho).2 u um us
  have io : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro x hi ho
    obtain ⟨u,um⟩ := some_end x
    exact (mem_filter.mp ho).2 u um ((mem_filter.mp hi).2 u um)
  have union_sub : I∪X∪O⊆G.edgeFinset :=
    union_subset (union_subset (filter_subset _ _) xsub) (filter_subset _ _)
  have all_edges := card_le_card union_sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨io,xo⟩),
    card_union_of_disjoint ix,xc,uc] at all_edges
  have internal_cover : S⊆I.biUnion Sym2.toFinset := by
    intro a am
    obtain ⟨b,bm,ab⟩ := td a
    have end_inside (v : V) (m : v∈s(a,b)) : v∈S :=
      (Sym2.mem_iff.mp m).elim (fun e=>e.symm ▸ am) (fun e=>e.symm ▸ bm)
    exact mem_biUnion.mpr ⟨s(a,b),mem_filter.mpr ⟨G.mem_edgeFinset.mpr ab,end_inside⟩,
      Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (.inl rfl))⟩
  have d (e : Sym2 V) : e.toFinset.card≤2 := by rw [Sym2.card_toFinset]; split <;> decide
  have isz : S.card≤2*I.card := by
    have z := (card_le_card internal_cover).trans (card_biUnion_le (s:=I) (t:=Sym2.toFinset))
    exact z.trans (by simpa [Nat.mul_comm] using (sum_le_sum (s:=I) (fun e _=>d e)))
  choose p pp using (fun e : O=>some_end e.val)
  let C := S∪(univ.image p)
  have csz : C.card≤S.card+O.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left (by simpa using (card_image_le (s:=(univ : Finset O)) (f:=p))) _)
  have cv : Covers G C := by
    intro a b adj
    by_cases as : a∈S
    · exact Or.inl (mem_union_left _ as)
    by_cases bs : b∈S
    · exact Or.inr (mem_union_left _ bs)
    have ee : s(a,b)∈O := mem_filter.mpr ⟨G.mem_edgeFinset.mpr adj,fun v m=>
      (Sym2.mem_iff.mp m).elim (fun e=>e.symm ▸ as) (fun e=>e.symm ▸ bs)⟩
    let x : O := ⟨s(a,b),ee⟩
    have px : p x∈C := mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
    obtain e|e := Sym2.mem_iff.mp (pp x)
    · exact Or.inl (e ▸ px)
    · exact Or.inr (e ▸ px)
  have mv := (matching_le_any_cover G cv).trans csz
  have tr := tree.card_edgeFinset
  have s := card_le_univ S
  omega

theorem bound (hn : 2≤Fintype.card V) (tree : G.IsTree) :
    2*matchingNumber G+2≤3*CompleteCycle.totalNumber G := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have d : CompleteCycle.TotalDominates G univ := by
    intro v
    obtain ⟨w,e⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v
    exact ⟨w,mem_univ _,e⟩
  have e : {m : ℕ | ∃ D : Finset V,CompleteCycle.TotalDominates G D ∧ D.card=m}.Nonempty :=
    ⟨_,univ,d,rfl⟩
  obtain ⟨D,h,dc⟩ := Nat.sInf_mem e
  change D.card=CompleteCycle.totalNumber G at dc
  exact dc ▸ bound_for_set G tree h

#print axioms bound
end TreeMatchingTotalBound
