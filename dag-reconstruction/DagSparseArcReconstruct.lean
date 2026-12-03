import DagDisconnected
import DagArcCount
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly DagArcCount DagTwoTails
open scoped BigOperators

namespace DagSparseArcReconstruct
set_option linter.unusedSimpArgs false

local instance (G : Graph n) : DecidableRel (weakSimple G).Adj := fun a b=>
  show Decidable (a≠b ∧ (G a b=true ∨ G b a=true)) from inferInstance

theorem sum_outdeg (G : Graph n) : (∑ v,outdeg G v)=∑ v,indeg G univ v := by
  classical
  have E (A : Graph n) (v : Fin n) : indeg A univ v=
      ∑ w : Fin n,if w≠v ∧ A w v=true then (1:ℕ) else 0 := by
    exact (Finset.sum_boole (fun w=>w≠v ∧ A w v=true) univ).symm
  change (∑ v,indeg (transpose G) univ v) = ∑ v,indeg G univ v
  simp only [E,transpose]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases e : a=b
  · subst b; simp
  · simp [e,Ne.symm e]

theorem weak_edges_le_arcs (G : Graph n) : ((weakSimple G).edgeFinset.card:ℤ)≤arcCount G univ := by
  classical
  let W := weakSimple G
  let I (a : Fin n) := univ.filter (fun v=>v≠a ∧ G v a=true)
  let O (a : Fin n) := univ.filter (fun v=>v≠a ∧ G a v=true)
  have each (a : Fin n) : W.degree a ≤ indeg G univ a+outdeg G a := by
    have wi : W.neighborFinset a⊆I a∪O a := by
      intro b hb
      obtain ⟨ab,h⟩ := W.mem_neighborFinset a b |>.mp hb
      rcases h with ba|ba
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ab.symm,ba⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ab.symm,ba⟩)
    rw [←card_neighborFinset_eq_degree]
    exact (card_le_card wi).trans (card_union_le _ _)
  have H := sum_le_sum (s:=(univ:Finset (Fin n))) (fun v _=>each v)
  rw [W.sum_degrees_eq_twice_card_edges,sum_add_distrib,sum_outdeg] at H
  have E : W.edgeFinset.card≤∑ v,indeg G univ v := by omega
  unfold arcCount
  exact_mod_cast E

theorem sparse_disconnected (G : Graph n) (h : arcCount G univ+1<(n:ℤ)) :
    ¬WeakConnected G univ := by
  classical
  intro c
  have con := (DagDisconnected.weak_univ_iff G).mp c
  have s := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α:=Fin n),Nat.card_eq_fintype_card (α:=(weakSimple G).edgeSet),
    Fintype.card_fin,←edgeFinset_card] at s
  have sz : (n:ℤ)≤((weakSimple G).edgeFinset.card:ℤ)+1 := by exact_mod_cast s
  have bound := weak_edges_le_arcs G
  omega

theorem reconstruct_sparse {G H : Graph (n+1)} (hn : 2≤n) (deck : SameDeck G H)
    (h : arcCount G univ<(n:ℤ)) : Iso G H :=
  DagDisconnected.reconstruct hn deck (sparse_disconnected G (by omega))

theorem reconstruct_eight_sparse {G H : Graph 8} (deck : SameDeck G H)
    (h : arcCount G univ≤6) : Iso G H :=
  reconstruct_sparse (n:=7) (by decide) deck (by omega)

#print axioms weak_edges_le_arcs
#print axioms reconstruct_sparse
#print axioms reconstruct_eight_sparse
end DagSparseArcReconstruct
