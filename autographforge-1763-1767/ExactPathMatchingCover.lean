import PathMatchingCover
import ExactPathTotal

namespace ClawFreeTree
open Finset SimpleGraph
open scoped Sym2
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem matching_le_any_cover {C : Finset V} (hc : Covers G C) :
    matchingNumber G≤C.card := by
  unfold matchingNumber
  apply csSup_le
  · exact ⟨0,∅,empty_subset _,by simp [MatchingTotal.Matching],rfl⟩
  rintro m ⟨M,sub,dis,rfl⟩
  have picks (e : M) : ∃ x : V,x∈e.val ∧ x∈C := by
    obtain ⟨z,hz,he⟩ := mem_image.mp (sub e.prop)
    induction z using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.toFinset_mk_eq] at he
      rcases hc _ _ (G.mem_edgeFinset.mp hz) with p|p
      · exact ⟨a,he ▸ mem_insert_self _ _,p⟩
      · exact ⟨b,he ▸ mem_insert_of_mem (mem_singleton_self _),p⟩
  choose x xe xc using picks
  let f (e : M) : C := ⟨x e,xc e⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    by_contra ne
    have eq : x a=x b := congrArg Subtype.val e
    exact Finset.disjoint_left.mp (dis _ a.prop _ b.prop ne) (xe a) (eq.symm ▸ xe b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem exact_path_matching_cover {n : ℕ} (F : pathGraph n ≃g G) :
    matchingNumber G=n/2 ∧ coverNumber G=n/2 := by
  let O := univ.filter fun x : Fin n=>x.val%2=1
  let C := O.map F.toEquiv.toEmbedding
  have hc : Covers G C := by
    intro x y xy
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,rfl⟩ := F.surjective y
    have step := pathGraph_adj.mp (F.map_rel_iff.mp xy)
    have p : a.val%2=1 ∨ b.val%2=1 := by omega
    rcases p with h|h
    · exact Or.inl (mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    · exact Or.inr (mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have sz : C.card=n/2 := by
    dsimp [C,O]
    rw [card_map,color_count _ _ (by decide)]
    omega
  have upper : coverNumber G≤C.card := Nat.sInf_le ⟨C,hc,rfl⟩
  rw [sz] at upper
  exact ⟨le_antisymm (sz ▸ matching_le_any_cover G hc) (path_matching_ge G F),
    le_antisymm upper (path_cover_ge G F)⟩

#print axioms exact_path_matching_cover
end ClawFreeTree
