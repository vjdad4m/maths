import EulerianGridSeparator
import EulerBoundary

namespace EulerianGrid
open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000

abbrev GridPos := Fin 6×Fin 6

def removedGrid (S : Finset V) : Finset GridPos :=
  univ.filter (fun p=>grid p.1 p.2∈S)
def markedRows (S : Finset V) := (removedGrid S).image Prod.fst
def markedCols (S : Finset V) := (removedGrid S).image Prod.snd
def core (S : Finset V) : Finset GridPos := univ \ ((markedRows S)×ˢ(markedCols S))

theorem removed_grid_card (S : Finset V) : (removedGrid S).card≤S.card := by
  have sub : (removedGrid S).image (fun p=>grid p.1 p.2)⊆S := by
    intro v h
    obtain ⟨p,pp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp pp).2
  rw [←card_image_of_injective _ grid_injective]
  exact card_le_card sub

theorem core_card (S : Finset V) :
    (core S).card+(markedRows S).card*(markedCols S).card=36 := by
  have h := card_sdiff_add_card_eq_card (subset_univ (markedRows S×ˢmarkedCols S))
  rw [card_product,card_univ,Fintype.card_prod] at h
  simpa only [core, Fintype.card_fin, Nat.reduceMul] using h

theorem core_reachable (S : Finset V) (hR : (markedRows S).card≤4) (hC : (markedCols S).card≤4) :
    let T : Finset V := univ \ S
    ∃ u : T,∀ p : core S,∃ v : T,v.val = grid p.val.1 p.val.2 ∧
      (G.induce (T : Set V)).Reachable u v := by
  let T := (univ : Finset V) \ S
  let J := G.induce (T : Set V)
  let W := removedGrid S
  let R := markedRows S
  let C := markedCols S
  have fewR : R.card≤4 := hR
  have fewC : C.card≤4 := hC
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
  let A := core S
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
  exact ⟨u,belongs⟩

#print axioms core_reachable
end EulerianGrid
