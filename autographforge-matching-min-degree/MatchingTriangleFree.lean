import MatchingDegreeBound
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem triangle_free_bound {M : Family V} (m : IsMaximum G M) (tri : G.CliqueFree 3) :
    G.minDegree≤M.card := by
  classical
  by_cases he : ∃ a b,G.Adj a b
  · obtain ⟨a,b,ab⟩ := he
    have d : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      rw [Finset.disjoint_left]
      intro x ha hb
      exact tri {a,b,x} (is3Clique_triple_iff.mpr ⟨ab,
        (G.mem_neighborFinset _ _).mp ha,(G.mem_neighborFinset _ _).mp hb⟩)
    have cap := card_le_card (subset_univ (G.neighborFinset a ∪ G.neighborFinset b))
    rw [card_union_of_disjoint d,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,
      card_univ] at cap
    have a₀ := G.minDegree_le_degree a
    have b₀ := G.minDegree_le_degree b
    have h : G.minDegree ≤ Fintype.card V/2 := by omega
    simpa only [min_eq_left h] using minimum_degree_bound G m
  · by_cases ne : Nonempty V
    · obtain ⟨v⟩ := ne
      have empty : G.neighborFinset v=∅ :=
        eq_empty_iff_forall_notMem.mpr (fun x hx=>he ⟨v,x,(G.mem_neighborFinset _ _).mp hx⟩)
      have deg := G.minDegree_le_degree v
      rw [←G.card_neighborFinset_eq_degree,empty,card_empty] at deg
      exact deg.trans (Nat.zero_le M.card)
    · let : Subsingleton V := ⟨fun a _ => False.elim (ne ⟨a⟩)⟩
      rw [G.minDegree_of_subsingleton]
      exact Nat.zero_le _

theorem row5075 {M : Family V} (m : IsMaximum G M) (bad : M.card<G.minDegree) :
    ¬G.CliqueFree 3 := fun t => (Nat.not_lt_of_ge (triangle_free_bound G m t)) bad

theorem row5074 {M : Family V} (m : IsMaximum G M) (bad : M.card<G.minDegree) :
    ¬G.IsBipartite := by
  intro b
  have two := chromaticNumber_le_two_iff_isBipartite.mpr b
  exact row5075 G m bad (cliqueFree_of_chromaticNumber_lt (two.trans_lt (by decide)))

theorem row5057 [Nonempty V] {M : Family V} (m : IsMaximum G M)
    (bad : 2*M.card<G.maxDegree) : ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  have cap := minimum_degree_bound G m
  rw [r.minDegree_eq] at cap
  rw [r.maxDegree_eq] at bad
  have dl : G.maxDegree < Fintype.card V := G.maxDegree_lt_card_verts
  rw [r.maxDegree_eq] at dl
  by_cases hd : d≤Fintype.card V/2
  · rw [min_eq_left hd] at cap
    omega
  · rw [min_eq_right (by omega)] at cap
    omega

#print axioms row5057
#print axioms row5074
#print axioms row5075
end MaximumMatchingAugment
