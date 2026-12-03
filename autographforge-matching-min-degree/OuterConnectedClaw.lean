import MatchingTotal
import RainbowExtension

namespace MaximumMatchingAugment.OuterConnectedIndependence
open SimpleGraph MatchingTotal Finset
set_option linter.unusedSimpArgs false

theorem claw_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (claw : RainbowExtension.ClawFree G)
    {D : Finset V} (dom : Dominates G D) : G.indepNum≤2*D.card := by
  classical
  obtain ⟨I,hi⟩ := G.exists_isNIndepSet_indepNum
  let C (d : V) := I∩insert d (G.neighborFinset d)
  have size (d : V) : (C d).card≤2 := by
    by_cases inI : d∈I
    · have h : C d⊆{d} := by
        intro a ah
        obtain ⟨aI,mm⟩ := mem_inter.mp ah
        rcases mem_insert.mp mm with eq|e
        · exact mem_singleton.mpr eq
        · have e' := (G.mem_neighborFinset _ _).mp e
          exact (hi.isIndepSet inI aI e'.ne e').elim
      exact (card_le_card h).trans (by simp)
    · by_contra! h
      obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := two_lt_card.mp h
      obtain ⟨aI,eA⟩ := mem_inter.mp ma
      obtain ⟨bI,eB⟩ := mem_inter.mp mb
      obtain ⟨cI,eC⟩ := mem_inter.mp mc
      have nb (v : V) (vI : v∈I) (vh : v∈insert d (G.neighborFinset d)) : G.Adj d v :=
        (G.mem_neighborFinset _ _).mp ((mem_insert.mp vh).resolve_left (fun e=>inI (e ▸ vI)))
      rcases claw d a b c (nb a aI eA) (nb b bI eB) (nb c cI eC) ab ac bc with e|e|e
      · exact hi.isIndepSet aI bI ab e
      · exact hi.isIndepSet aI cI ac e
      · exact hi.isIndepSet bI cI bc e
  have covers : I⊆D.biUnion C := by
    intro x h
    rcases dom x with m|⟨d,dd,e⟩
    · exact mem_biUnion.mpr ⟨x,m,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
    · exact mem_biUnion.mpr ⟨d,dd,mem_inter.mpr ⟨h,mem_insert_of_mem
        ((G.mem_neighborFinset _ _).mpr e.symm)⟩⟩
  rw [←hi.card_eq]
  calc
    _ ≤ (D.biUnion C).card := card_le_card covers
    _ ≤ ∑ d∈D,(C d).card := card_biUnion_le
    _ ≤ ∑ _d∈D,(2:ℕ) := sum_le_sum fun d _=>size d
    _ = _ := by simp [Nat.mul_comm]

#print axioms claw_bound
end MaximumMatchingAugment.OuterConnectedIndependence
