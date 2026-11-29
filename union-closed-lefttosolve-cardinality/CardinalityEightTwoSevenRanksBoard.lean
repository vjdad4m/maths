import CardinalityEightTwoSevenRanksZero
import CardinalityEightTwoSevenRanksOne0
import CardinalityEightTwoSevenRanksOne1
import CardinalityEightTwoSevenRanksOne2
import CardinalityEightTwoSevenRanksOne3
import CardinalityEightTwoSevenRanksOne4
import CardinalityEightTwoSevenRanksOne5
import CardinalityEightTwoSevenRanksOne6
import CardinalityEightTwoSevenRanksTwo0
import CardinalityEightTwoSevenRanksTwo1
import CardinalityEightTwoSevenRanksTwo2
import CardinalityEightTwoSevenRanksTwo3
import CardinalityEightTwoSevenRanksTwo4
import CardinalityEightTwoSevenRanksTwo5
import CardinalityEightTwoSevenRanksTwo6

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

theorem v1 : ∀ s ∈ sixMasks,
    auditCliques (good {s}) (fun Q => decide (∀ a ∈ Q, a ||| s = s))
      256 14 (board {s} 4) ∅ = true := by
  intro s hs
  have h := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hs)).1
  have hl : 63 ≤ s := by
    have d : ∀ s ∈ sixMasks, 63 ≤ s := by decide +kernel
    exact d s hs
  by_cases q0 : s < 123
  · exact v1_0 s hs (by omega) q0
  by_cases q1 : s < 175
  · exact v1_1 s hs (by omega) q1
  by_cases q2 : s < 190
  · exact v1_2 s hs (by omega) q2
  by_cases q3 : s < 221
  · exact v1_3 s hs (by omega) q3
  by_cases q4 : s < 237
  · exact v1_4 s hs (by omega) q4
  by_cases q5 : s < 246
  · exact v1_5 s hs (by omega) q5
  exact v1_6 s hs (by omega) h

theorem v2 : ∀ S ∈ smallSexticProfiles, sexticPairValid S →
    searchClique (good S) 256 19 (board S 4) = false := by
  intro S hS hv
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  obtain ⟨a,b,hn,e⟩ := card_eq_two.mp hc
  have ha : a ∈ sixMasks := hs (e.symm ▸ mem_insert_self _ _)
  have hb : b ∈ sixMasks := hs (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have go (c d : ℕ) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks) (hcd : c < d)
      (hval : sexticPairValid {c,d}) : searchClique (good {c,d}) 256 19 (board {c,d} 4) = false := by
    have h := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
    have hl : 63 ≤ c := by
      have d' : ∀ s ∈ sixMasks, 63 ≤ s := by decide +kernel
      exact d' c hc
    by_cases q0 : c < 123
    · exact v2_0 c hc (by omega) q0 d hd hcd hval
    by_cases q1 : c < 175
    · exact v2_1 c hc (by omega) q1 d hd hcd hval
    by_cases q2 : c < 190
    · exact v2_2 c hc (by omega) q2 d hd hcd hval
    by_cases q3 : c < 221
    · exact v2_3 c hc (by omega) q3 d hd hcd hval
    by_cases q4 : c < 237
    · exact v2_4 c hc (by omega) q4 d hd hcd hval
    by_cases q5 : c < 246
    · exact v2_5 c hc (by omega) q5 d hd hcd hval
    exact v2_6 c hc (by omega) h d hd hcd hval
  subst S
  by_cases hlt : a < b
  · exact go a b ha hb hlt hv
  · have eqp : ({a,b} : Finset ℕ) = {b,a} := by ext i; simp [or_comm]
    rw [eqp]
    exact go b a hb ha (by omega) (by rwa [← eqp])

#print axioms v1
#print axioms v2
end UnionClosedBoundary.EightTwoSeven
