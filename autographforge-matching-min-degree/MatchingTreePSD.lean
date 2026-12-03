import MatchingSlaterSingleton
import AutoGraphForge373

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

theorem row5076 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (bad : M.card<AutoGraphForge373.psd G) : ¬G.IsTree := by
  intro t
  obtain ⟨x⟩ := t.connected.nonempty
  obtain ⟨z,zx⟩ := exists_ne x
  obtain ⟨y,e⟩ := (t.connected x z).nonempty_neighborSet_left zx.symm
  have em : ({x,y}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨x,y,e,rfl⟩
  have max := m.2.2 {({x,y}:Finset V)} (singleton_subset_iff.mpr em) (by simp [Matching])
  rw [card_singleton] at max
  rw [AutoGraphForge373.tree_psd_one G t] at bad
  omega

theorem singleton_psd_sharp :
    let G : SimpleGraph Unit := ⊥
    IsMaximum G (∅ : Family Unit) ∧ AutoGraphForge373.psd G = 1 ∧ G.IsTree := by
  exact ⟨singleton_sharp.1,AutoGraphForge373.tree_psd_one _ singleton_sharp.2.2,singleton_sharp.2.2⟩

#print axioms row5076
#print axioms singleton_psd_sharp
end MaximumMatchingAugment
