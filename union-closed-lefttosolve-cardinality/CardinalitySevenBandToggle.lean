import CardinalitySevenIndividualDeficit

namespace UnionClosedBoundary.FiniteMask
open Finset
open scoped symmDiff

def sevenBandToggle (i : Fin 6) (a b : Fin 65) : Finset ℕ :=
  sevenDeepBasis i ∆ (({a.val,b.val} : Finset ℕ).filter (fun k => k<64))

theorem sevenBand_toggle_comm (i : Fin 6) (a b : Fin 65) :
    sevenBandToggle i a b = sevenBandToggle i b a := by
  unfold sevenBandToggle
  rw [pair_comm]

theorem sevenBand_toggle_cover (i : Fin 6) (S : Finset ℕ)
    (lim : ∀ a∈S,a<64) (known : ∀ a∈sevenUpperKnown,a∈S)
    (deep : (∑ a∈S,sevenUpperScore i.val a)≤ -194) :
    ∃ a b : Fin 65, a.val≤b.val ∧ S=sevenBandToggle i a b := by
  let D := S ∆ sevenDeepBasis i
  have bnd : (6:ℤ)*(D.card:ℤ) ≤ (∑ a∈S,sevenUpperScore i.val a)+211 :=
    sevenDeep_deficit_cost i S lim known
  have small : D.card≤2 := by omega
  have ub (k : ℕ) (m : k∈D) : k<64 := by
    rcases (mem_symmDiff.mp m) with z|z
    · exact lim _ z.1
    · exact mem_range.mp (mem_filter.mp z.1).1
  have recover : S=sevenDeepBasis i ∆ D := by
    ext a
    by_cases aS : a∈S <;> by_cases aB : a∈sevenDeepBasis i <;> simp [D,mem_symmDiff,aS,aB]
  have raw : ∃ a b : Fin 65, S=sevenBandToggle i a b := by
    rcases (show D.card=0∨D.card=1∨D.card=2 by omega) with e|e|e
    · refine ⟨64,64,?_⟩
      rw [recover, card_eq_zero.mp e]
      have q : ({(64:ℕ),64} : Finset ℕ).filter (fun k => k<64)=∅ := by decide +kernel
      unfold sevenBandToggle
      change sevenDeepBasis i ∆ (∅ : Finset ℕ) =
        sevenDeepBasis i ∆ ({(64:ℕ),64} : Finset ℕ).filter (fun k => k<64)
      rw [q]
    · obtain ⟨a,ea⟩ := card_eq_one.mp e
      have aL : a<64 := ub a (ea.symm ▸ (by simp))
      refine ⟨⟨a,by omega⟩,64,?_⟩
      rw [recover,ea]
      congr 1
      ext k
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl,aL⟩
      · rintro ⟨h,lt⟩
        rcases h with h|rfl
        · exact h
        · omega
    · obtain ⟨a,b,_,e⟩ := card_eq_two.mp e
      have aL : a<64 := ub a (e.symm ▸ (by simp))
      have bL : b<64 := ub b (e.symm ▸ (by simp))
      refine ⟨⟨a,by omega⟩,⟨b,by omega⟩,?_⟩
      rw [recover,e]
      congr 1
      ext k
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · intro z
        exact ⟨z,z.elim (fun h => h.symm ▸ aL) (fun h => h.symm ▸ bL)⟩
      · exact And.left
  obtain ⟨a,b,rel⟩ := raw
  by_cases ord : a.val≤b.val
  · exact ⟨a,b,ord,rel⟩
  · exact ⟨b,a,by omega,rel.trans (sevenBand_toggle_comm i a b)⟩

#print axioms sevenBand_toggle_cover
end UnionClosedBoundary.FiniteMask
