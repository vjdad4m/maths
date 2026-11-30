import CardinalitySixUpperLP
import Mathlib.Data.Finset.SymmDiff

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

def sixPairBase : Finset ℕ :=
  (range 32).filter (fun a => a<8 ∨ a∈sixUpperKnown)

def sixPairOptional : Finset ℕ :=
  (range 32).filter (fun a => a∉sixPairBase ∧ a.testBit 3≠a.testBit 4)

def sixPairDomain : Finset ℕ := sixPairBase ∪ sixPairOptional

def sixPairCredit (a : ℕ) : ℤ := sixUpperScore 3 a + sixUpperScore 4 a

private theorem sixPair_domain_score : (∑ a∈sixPairDomain,sixPairCredit a) = -70 := by
  decide +kernel

private theorem sixPair_base_score : (∑ a∈sixPairBase,sixPairCredit a) = -56 := by
  decide +kernel

private theorem sixPair_extra_cost : ∀ a : Fin 32, a.val∉sixPairDomain →
    (14:ℤ)≤sixPairCredit a.val := by decide +kernel

private theorem sixPair_remove_base_cost : ∀ a : Fin 32, a.val∈sixPairBase →
    a.val∉sixUpperKnown → sixPairCredit a.val≤ -14 := by decide +kernel

private theorem sixPair_optional_credit : ∀ a∈sixPairOptional, sixPairCredit a = -1 := by
  decide +kernel

private theorem sixPair_bounded : ∀ a∈sixPairDomain, a<32 := by decide +kernel

private theorem sixPair_extend (S : Finset ℕ) (lim : ∀ a∈S,a<32) (w : ℕ→ℤ) :
    (∑ a∈range 32, if a∈S then w a else 0) = ∑ a∈S,w a := by
  classical
  rw [←sum_filter]
  have filt : (range 32).filter (fun a => a∈S)=S := by
    ext a
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun u => ⟨lim a u,u⟩⟩
  rw [filt]

/-- Strong pair deficits force every footprint avoiding both points and
forbid every nonmandatory footprint containing both. The only free bits
are the two wings containing exactly one point of the pair. -/
theorem sixPair_deep_structure (S : Finset ℕ) (lim : ∀ a∈S,a<32)
    (known : ∀ a∈sixUpperKnown,a∈S)
    (deep : (∑ a∈S,sixPairCredit a)≤ -57) :
    sixPairBase⊆S ∧ S⊆sixPairDomain ∧
    (∑ a∈S,sixPairCredit a) = -56-((S \ sixPairBase).card:ℤ) := by
  classical
  let D := (sixPairBase \ S) ∪ (S \ sixPairDomain)
  let w := sixPairCredit
  have dl (a : ℕ) (h : a∈D) : a<32 := by
    rcases mem_union.mp h with e|e
    · exact sixPair_bounded _ (mem_union_left _ (mem_sdiff.mp e).1)
    · exact lim _ (mem_sdiff.mp e).1
  have termwise (a : ℕ) (ha : a∈range 32) :
      (if a∈D then (14:ℤ) else 0) ≤ (if a∈S then w a else 0) -
        (if a∈sixPairDomain then w a else 0) := by
    have limA := mem_range.mp ha
    by_cases inS : a∈S
    · by_cases inDom : a∈sixPairDomain
      · simp [D,inS,inDom]
      · have p : (14:ℤ)≤w a := sixPair_extra_cost ⟨a,limA⟩ inDom
        simpa [D,inS,inDom] using p
    · by_cases inBase : a∈sixPairBase
      · have supplied : a∈sixPairDomain := mem_union_left _ inBase
        have kn : a∉sixUpperKnown := fun e => inS (known _ e)
        have p : w a≤ -14 := sixPair_remove_base_cost ⟨a,limA⟩ inBase kn
        have d : (14:ℤ)≤ -w a := by omega
        simpa [D,inS,inBase,supplied] using d
      · by_cases inDom : a∈sixPairDomain
        · have side : a∈sixPairOptional := (mem_union.mp inDom).resolve_left inBase
          have v : w a = -1 := sixPair_optional_credit _ side
          simp [D,inS,inDom,inBase,v]
        · simp [D,inS,inDom,inBase]
  have sum := sum_le_sum termwise
  rw [sum_sub_distrib,sixPair_extend D dl,sixPair_extend S lim,
    sixPair_extend sixPairDomain sixPair_bounded] at sum
  change (∑ _∈D,(14:ℤ)) ≤ (∑ a∈S,sixPairCredit a) -
    (∑ a∈sixPairDomain,sixPairCredit a) at sum
  rw [sixPair_domain_score,sum_const,nsmul_eq_mul] at sum
  have d0 : D.card=0 := by omega
  have no : D=∅ := card_eq_zero.mp d0
  have base_in : sixPairBase⊆S := by
    intro a aB
    by_contra aS
    have m : a∈D := mem_union_left _ (mem_sdiff.mpr ⟨aB,aS⟩)
    rw [no] at m
    exact notMem_empty a m
  have dom : S⊆sixPairDomain := by
    intro a aS
    by_contra aD
    have m : a∈D := mem_union_right _ (mem_sdiff.mpr ⟨aS,aD⟩)
    rw [no] at m
    exact notMem_empty a m
  refine ⟨base_in,dom,?_⟩
  have all (a : ℕ) (aC : a∈S \ sixPairBase) : sixPairCredit a = -1 := by
    obtain ⟨aS,aB⟩ := mem_sdiff.mp aC
    exact sixPair_optional_credit _ ((mem_union.mp (dom aS)).resolve_left aB)
  have split := sum_sdiff (f := sixPairCredit) base_in
  rw [sum_congr rfl all,sum_const,nsmul_eq_mul,sixPair_base_score] at split
  omega

#print axioms sixPair_deep_structure
end UnionClosedBoundary.FiniteMask
