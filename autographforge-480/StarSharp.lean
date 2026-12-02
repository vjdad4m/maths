import ForestDegree
import Mathlib.Combinatorics.SimpleGraph.Star

namespace StarSharp
open Finset SimpleGraph CographPSD
variable (d : ℕ)

abbrev Star := starGraph (0 : Fin (d+1))

theorem star_max_degree : (Star d).maxDegree=d := by
  apply le_antisymm
  · apply (Star d).maxDegree_le_of_forall_degree_le
    intro v
    have H := (Star d).degree_lt_card_verts v
    rw [Fintype.card_fin] at H
    omega
  · have H := (Star d).degree_le_maxDegree (0 : Fin (d+1))
    rw [degree_starGraph_center,Fintype.card_fin] at H
    omega

theorem upper (k : ℕ) (hk : 0<k) (kd : k<d) :
    forcingNumber (Star d) k≤d-k := by
  classical
  let e : Fin (d-k) ↪ Fin (d+1) :=
    ⟨fun i=>⟨i.val+1,by have h:=i.isLt; omega⟩,
      fun i j h=>Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let S := (univ : Finset (Fin (d-k))).map e
  have C : S.card=d-k := by simp [S]
  have no0 : (0 : Fin (d+1))∉S := by
    intro h
    obtain ⟨i,_,h⟩ := mem_map.mp h
    have hn := congrArg Fin.val h
    change i.val+1=0 at hn
    omega
  have force : Forces (Star d) k S := by
    intro X SX st
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [C]; omega : 0<S.card)
    have nv : v≠(0 : Fin (d+1)) := fun h=>no0 (h ▸ hv)
    have H : ((Star d).neighborFinset v\X).card≤k := by
      have c := card_le_card (sdiff_subset (s:=(Star d).neighborFinset v) (t:=X))
      rw [card_neighborFinset_eq_degree,degree_starGraph_of_ne_center nv] at c
      omega
    have zeroIn := st v (SX hv) H ((Star d).mem_neighborFinset v 0 |>.mpr
      (starGraph_center_adj' nv.symm))
    have fin := card_le_card (insert_subset zeroIn SX)
    rw [card_insert_of_notMem no0,C] at fin
    have bound := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ,Fintype.card_fin] at bound
    have c : ((Star d).neighborFinset 0\X).card≤k := by
      have f : (Star d).neighborFinset 0\X⊆(univ : Finset (Fin (d+1)))\X := by
        intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      have b := card_le_card f
      omega
    apply eq_univ_of_forall
    intro x
    by_cases h : x=0
    · exact h.symm ▸ zeroIn
    · exact st 0 zeroIn c ((Star d).mem_neighborFinset 0 x |>.mpr (starGraph_center_adj (Ne.symm h)))
  exact Nat.sInf_le (s:={n | ∃ S : Finset (Fin (d+1)),S.card=n ∧ Forces (Star d) k S})
    ⟨S,C,force⟩

theorem exact_sharp (k : ℕ) (hk : 0<k) (kd : k<d) :
    forcingNumber (Star d) k=d-k := by
  apply le_antisymm (upper d k hk kd)
  have f := ForestDegree.forest_max_degree (Star d) k (isAcyclic_starGraph 0)
  rw [star_max_degree d] at f
  omega

theorem star_class :
    (Star d).IsTree ∧ (Star d).IsBipartite ∧
    ∀ q : ℕ,IsEmpty (cycleGraph (q+4) ↪g (Star d)) := by
  refine ⟨isTree_starGraph 0,?_,?_⟩
  · classical
    let color (u : Fin (d+1)) : Fin 2 := if u=0 then 0 else 1
    refine ⟨Coloring.mk color ?_⟩
    intro a b e
    obtain ⟨ab,h⟩ := starGraph_adj.mp e
    rcases h with rfl|rfl
    · simp [color,ab.symm]
    · simp [color,ab]
  · intro q
    refine ⟨fun e=>?_⟩
    have h : (cycleGraph (q+4)).IsAcyclic := (isAcyclic_starGraph _).embedding e
    exact h (cycleGraph.cycle (q+1)) cycleGraph.isCycle_cycle

#print axioms exact_sharp
#print axioms star_class
end StarSharp
