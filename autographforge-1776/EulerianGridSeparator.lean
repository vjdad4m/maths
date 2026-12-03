import EulerianGridGraph
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

namespace EulerianGrid
open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000

def WellSplit (T : Finset V) : Prop :=
  ∀ u : T,Nat.card {v : T // (G.induce (T : Set V)).Reachable u v}≤(T.card+1)/2

noncomputable def splitting : ℕ :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ WellSplit (univ \ S)}

theorem giant (S : Finset V) (small : S.card≤3) :
    let T : Finset V := univ \ S
    ∃ u : T,27≤Nat.card {v : T // (G.induce (T : Set V)).Reachable u v} := by
  let T := (univ : Finset V) \ S
  let J := G.induce (T : Set V)
  let W := (univ : Finset (Fin 6×Fin 6)).filter (fun p=>grid p.1 p.2∈S)
  let R := W.image Prod.fst
  let C := W.image Prod.snd
  have wall : W.image (fun p=>grid p.1 p.2)⊆S := by
    intro _ hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact (mem_filter.mp hx).2
  have ww := card_le_card wall
  rw [card_image_of_injective _ grid_injective] at ww
  have fewR : R.card≤3 := card_image_le.trans (ww.trans small)
  have fewC : C.card≤3 := card_image_le.trans (ww.trans small)
  have openRow : ∃ r : Fin 6,r∉R := by
    by_contra! all
    rw [eq_univ_of_forall all,card_univ,Fintype.card_fin] at fewR
    omega
  have openCol : ∃ c : Fin 6,c∉C := by
    by_contra! all
    rw [eq_univ_of_forall all,card_univ,Fintype.card_fin] at fewC
    omega
  obtain ⟨r0,hr⟩ := openRow
  obtain ⟨c0,hc⟩ := openCol
  have row_kept (r c : Fin 6) (h : r∉R) : grid r c∈T := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hs
    exact h (mem_image.mpr ⟨(r,c),mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩)
  have col_kept (r c : Fin 6) (h : c∉C) : grid r c∈T := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hs
    exact h (mem_image.mpr ⟨(r,c),mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩)
  let u : T := ⟨grid r0 c0,row_kept r0 c0 hr⟩
  let rowWalk (r : Fin 6) (p : r∉R) : pathGraph 6→g J :=
    ⟨fun c=>⟨grid r c,row_kept r c p⟩,fun e=>row_edge _ _ _ e⟩
  let colWalk (c : Fin 6) (p : c∉C) : pathGraph 6→g J :=
    ⟨fun r=>⟨grid r c,col_kept r c p⟩,fun e=>col_edge _ _ _ e⟩
  let A := (univ : Finset (Fin 6×Fin 6)) \ (R×ˢ C)
  have prod : (R×ˢ C).card≤9 := by
    rw [card_product]
    exact (Nat.mul_le_mul fewR fewC).trans_eq (by decide)
  have big : 27≤A.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ (R×ˢ C))
    change A.card+(R×ˢ C).card=(univ : Finset (Fin 6×Fin 6)).card at h
    rw [card_univ,Fintype.card_prod] at h
    simp only [Fintype.card_fin] at h
    omega
  have belongs (p : A) : ∃ v : T,v.val=grid p.val.1 p.val.2 ∧ J.Reachable u v := by
    obtain ⟨⟨r,c⟩,rc⟩ := p
    have out := (mem_sdiff.mp rc).2
    by_cases nr : r∈R
    · have nc : c∉C := fun k=>out (mem_product.mpr ⟨nr,k⟩)
      let v := colWalk c nc r
      have h1 := (pathGraph_preconnected 6 c0 c).map (rowWalk r0 hr)
      have h2 := (pathGraph_preconnected 6 r0 r).map (colWalk c nc)
      exact ⟨v,rfl,h1.trans h2⟩
    · let v := rowWalk r nr c
      have h1 := (pathGraph_preconnected 6 r0 r).map (colWalk c0 hc)
      have h2 := (pathGraph_preconnected 6 c0 c).map (rowWalk r nr)
      exact ⟨v,rfl,h1.trans h2⟩
  choose v val reach using belongs
  let F (p : A) : {v : T // J.Reachable u v} := ⟨v p,reach p⟩
  have inj : Function.Injective F := by
    intro a b e
    apply Subtype.ext
    apply grid_injective
    have h := congrArg (fun x : {v : T // J.Reachable u v}=>x.val.val) e
    change (v a).val=(v b).val at h
    rwa [val a,val b] at h
  have le := Nat.card_le_card_of_injective F inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at le
  exact ⟨u,big.trans le⟩

theorem no_small_split (S : Finset V) (small : S.card≤3) :
    ¬WellSplit (univ \ S) := by
  intro h
  obtain ⟨u,k⟩ := giant S small
  have l := h u
  have t : ((univ : Finset V) \ S).card≤52 := by
    have s := card_le_univ ((univ : Finset V) \ S)
    simpa using s
  omega

theorem splitting_at_least_four : 4≤splitting := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ WellSplit (univ \ S)}
  have non : A.Nonempty := by
    refine ⟨(univ : Finset V).card,univ,rfl,?_⟩
    intro x
    have h := x.prop
    simp at h
  obtain ⟨S,sz,yes⟩ := Nat.sInf_mem non
  change S.card=splitting at sz
  by_contra! low
  exact no_small_split S (by omega) yes

end EulerianGrid
