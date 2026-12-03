import MatchingTreePSD

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

theorem row5089 {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (h : 3*m=AutoGraphForge373.psd G+10) : ¬G.IsTree := by
  intro t
  rw [AutoGraphForge373.tree_psd_one G t] at h
  omega

theorem row5091 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (h : 2*M.card=3*G.minDegree+4) : ¬G.IsTree := by
  intro t
  by_cases nt : Nontrivial V
  · rw [t.minDegree_eq_one_of_nontrivial] at h
    omega
  · let : Subsingleton V := not_nontrivial_iff_subsingleton.mp nt
    have empty : M=∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp=>?_
      obtain ⟨x,y,e,_⟩ := (edge_iff' G _).mp (m.1 hp)
      exact e.ne (Subsingleton.elim _ _)
    rw [empty,card_empty,G.minDegree_of_subsingleton] at h
    omega

#print axioms row5089
#print axioms row5091
end MaximumMatchingAugment
