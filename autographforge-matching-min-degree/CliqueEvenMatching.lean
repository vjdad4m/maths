import MaximumMatchingAugment
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every clique of even size can be partitioned into adjacent pairs. -/
theorem match_even_clique (n : ℕ) (S : Finset V) (size : S.card=2*n)
    (clique : G.IsClique (S:Set V)) :
    ∃ M : Family V,M⊆edges G ∧ Matching M ∧ used M=S ∧ M.card=n := by
  classical
  induction n generalizing S with
  | zero =>
    have e : S=∅ := card_eq_zero.mp (by simpa using size)
    subst S
    exact ⟨∅,empty_subset _,by simp [Matching],by simp [used],by simp⟩
  | succ n ih =>
    have big : 1<S.card := by omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
    let T := (S.erase a).erase b
    have tc : T.card=2*n := by
      unfold T
      rw [card_erase_of_mem (by simp [hb,ab.symm]),card_erase_of_mem ha]
      omega
    have inc : T⊆S := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨M,sub,mat,U,count⟩ := ih T tc (clique.subset inc)
    let e : Finset V := {a,b}
    have edge : e∈edges G := (edge_iff' G _).mpr ⟨a,b,clique ha hb ab,rfl⟩
    have dis (p : Finset V) (hp : p∈M) : Disjoint e p := by
      rw [Finset.disjoint_left]
      intro x xe xp
      have xt : x∈T := U ▸ mem_used.mpr ⟨p,hp,xp⟩
      rcases (show x=a ∨ x=b by simpa [e] using xe) with rfl|rfl
      · exact ne_of_mem_erase (mem_of_mem_erase xt) rfl
      · exact ne_of_mem_erase xt rfl
    have fr : e∉M := by
      intro h
      exact Finset.disjoint_left.mp (dis e h) (by simp [e] : a∈e) (by simp [e] : a∈e)
    refine ⟨insert e M,insert_subset edge sub,add_matching mat dis,?_ ,?_⟩
    · change (insert e M).biUnion id = S
      rw [Finset.biUnion_insert]
      change e ∪ used M=S
      rw [U]
      ext x
      by_cases xa : x=a
      · subst x
        simp [e,ha]
      by_cases xb : x=b
      · subst x
        simp [e,hb]
      · simp [T,e,xa,xb]
    · rw [card_insert_of_notMem fr,count]

#print axioms match_even_clique
end MaximumMatchingAugment
