import CardinalityEightTwoSevenDenseOut0
import CardinalityEightTwoSevenDenseOut1
import CardinalityEightTwoSevenDenseOut2
import CardinalityEightTwoSevenDenseOut3
import CardinalityEightTwoSevenDenseOut4
import CardinalityEightTwoSevenDenseOut5
import CardinalityEightTwoSevenDenseOut6
import CardinalityEightTwoSevenDenseTwo0
import CardinalityEightTwoSevenDenseTwo1
import CardinalityEightTwoSevenDenseTwo2
import CardinalityEightTwoSevenDenseTwo3
import CardinalityEightTwoSevenDenseTwo4
import CardinalityEightTwoSevenDenseTwo5
import CardinalityEightTwoSevenDenseTwo6

import CardinalityEightTwoSevenThreeFast0
import CardinalityEightTwoSevenThreeFast1
import CardinalityEightTwoSevenThreeFast2
import CardinalityEightTwoSevenThreeFast3
import CardinalityEightTwoSevenThreeFast4
import CardinalityEightTwoSevenThreeFast5
import CardinalityEightTwoSevenThreeFast6
import CardinalityEightTwoSevenThreeFast7
import CardinalityEightTwoSevenThreeFast8
import CardinalityEightTwoSevenThreeFast9
import CardinalityEightTwoSevenThreeFast10
import CardinalityEightTwoSevenThreeFast11
import CardinalityEightTwoSevenThreeFast12
import CardinalityEightTwoSevenThreeFast13

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

private theorem range6 (a : ℕ) (h : a ∈ sixMasks) : 63 ≤ a ∧ a < 256 := by
  have hb : ∀ a ∈ sixMasks, 63 ≤ a ∧ a < 256 := by decide +kernel
  exact hb a h

theorem anyOutside (s : ℕ) (hs : s ∈ sixMasks) (a : ℕ) (ha : a ∈ board {s} 4)
    (he : a ||| s ≠ s) : outsideCheck s a := by
  obtain ⟨hl,hu⟩ := range6 s hs
  by_cases e0 : s < 123
  · exact out_0 s hs (by omega) e0 a ha he
  by_cases e1 : s < 175
  · exact out_1 s hs (by omega) e1 a ha he
  by_cases e2 : s < 190
  · exact out_2 s hs (by omega) e2 a ha he
  by_cases e3 : s < 221
  · exact out_3 s hs (by omega) e3 a ha he
  by_cases e4 : s < 237
  · exact out_4 s hs (by omega) e4 a ha he
  by_cases e5 : s < 246
  · exact out_5 s hs (by omega) e5 a ha he
  exact out_6 s hs (by omega) hu a ha he

theorem twoProfiles (S : Finset ℕ) (hsub : S ⊆ sixMasks) (hc : S.card = 2)
    (hv : sexticPairValid S) : profileCheck S := by
  obtain ⟨a,b,hn,e⟩ := card_eq_two.mp hc
  have ha : a ∈ sixMasks := hsub (e.symm ▸ mem_insert_self _ _)
  have hb : b ∈ sixMasks := hsub (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have go (c d : ℕ) (hc : c ∈ sixMasks) (hd : d ∈ sixMasks) (hcd : c < d)
      (hval : sexticPairValid {c,d}) : profileCheck {c,d} := by
    obtain ⟨hl,hu⟩ := range6 c hc
    by_cases e0 : c < 123
    · exact qtwo_0 c hc (by omega) e0 d hd hcd hval
    by_cases e1 : c < 175
    · exact qtwo_1 c hc (by omega) e1 d hd hcd hval
    by_cases e2 : c < 190
    · exact qtwo_2 c hc (by omega) e2 d hd hcd hval
    by_cases e3 : c < 221
    · exact qtwo_3 c hc (by omega) e3 d hd hcd hval
    by_cases e4 : c < 237
    · exact qtwo_4 c hc (by omega) e4 d hd hcd hval
    by_cases e5 : c < 246
    · exact qtwo_5 c hc (by omega) e5 d hd hcd hval
    exact qtwo_6 c hc (by omega) hu d hd hcd hval
  subst S
  by_cases h : a < b
  · exact go a b ha hb h hv
  · have hEq : ({a,b} : Finset ℕ) = {b,a} := by ext i; simp [or_comm]
    rw [hEq]
    exact go b a hb ha (by omega) (by rwa [← hEq])

theorem threeProfiles (S R : Finset ℕ) (hsub : S ⊆ sixMasks) (hc : S.card = 3)
    (hv : sexticPairValid S)
    (hr : ∀ x ∈ R, x ∈ board S 4)
    (hg : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → good S x y = true) :
    R.card ≤ 24 := by
  have hnon : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hnon
  have ha : a ∈ S := min'_mem _ _
  have hrem : (S.erase a).card = 2 := by rw [card_erase_of_mem ha,hc]
  obtain ⟨b,c,hbc,hR⟩ := card_eq_two.mp hrem
  have hb : b ∈ S.erase a := hR.symm ▸ mem_insert_self _ _
  have hc' : c ∈ S.erase a := hR.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  have hac : a < c := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hc').2) (mem_erase.mp hc').1.symm
  have he : S = {a,b,c} := by rw [← hR,insert_erase ha]
  have go (x y z : ℕ) (hx : x ∈ sixMasks) (hy : y ∈ sixMasks) (hz : z ∈ sixMasks)
      (hxy : x < y) (hyz : y < z) (heq : S = {x,y,z}) : R.card ≤ 24 := by
    have hg' (u v : ℕ) (hu : u ∈ S) (hv' : v ∈ S) (hlt : u < v) : fastHigh u v = true := by
      rcases hv u hu v hv' with h|h|h|h|h
      · exact actual_high_pair u v (hsub hu) (hsub hv') hlt (Or.inl h)
      · have hs6 : width (u ||| v) = 6 := by
          exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp (hsub h))).2
        exact actual_high_pair u v (hsub hu) (hsub hv') hlt (Or.inr (Or.inl hs6))
      · exact actual_high_pair u v (hsub hu) (hsub hv') hlt (Or.inr (Or.inr (Or.inl h)))
      · exact actual_high_pair u v (hsub hu) (hsub hv') hlt (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact actual_high_pair u v (hsub hu) (hsub hv') hlt (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hxS : x ∈ S := heq.symm ▸ mem_insert_self _ _
    have hyS : y ∈ S := heq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hzS : z ∈ S := heq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have g1 := hg' x y hxS hyS hxy
    have g2 := hg' x z hxS hzS (hxy.trans hyz)
    have g3 := hg' y z hyS hzS hyz
    refine cap_from_fast x y z ?_ R ?_ ?_
    · obtain ⟨hl,hu⟩ := range6 x hx
      by_cases ei0 : x < 95
      · exact verified_fast_0 x hx (by omega) ei0 y hy hxy g1 z hz hyz g2 g3
      by_cases ei1 : x < 111
      · exact verified_fast_1 x hx (by omega) ei1 y hy hxy g1 z hz hyz g2 g3
      by_cases ei2 : x < 119
      · exact verified_fast_2 x hx (by omega) ei2 y hy hxy g1 z hz hyz g2 g3
      by_cases ei3 : x < 123
      · exact verified_fast_3 x hx (by omega) ei3 y hy hxy g1 z hz hyz g2 g3
      by_cases ei4 : x < 125
      · exact verified_fast_4 x hx (by omega) ei4 y hy hxy g1 z hz hyz g2 g3
      by_cases ei5 : x < 126
      · exact verified_fast_5 x hx (by omega) ei5 y hy hxy g1 z hz hyz g2 g3
      by_cases ei6 : x < 159
      · exact verified_fast_6 x hx (by omega) ei6 y hy hxy g1 z hz hyz g2 g3
      by_cases ei7 : x < 175
      · exact verified_fast_7 x hx (by omega) ei7 y hy hxy g1 z hz hyz g2 g3
      by_cases ei8 : x < 183
      · exact verified_fast_8 x hx (by omega) ei8 y hy hxy g1 z hz hyz g2 g3
      by_cases ei9 : x < 187
      · exact verified_fast_9 x hx (by omega) ei9 y hy hxy g1 z hz hyz g2 g3
      by_cases ei10 : x < 189
      · exact verified_fast_10 x hx (by omega) ei10 y hy hxy g1 z hz hyz g2 g3
      by_cases ei11 : x < 190
      · exact verified_fast_11 x hx (by omega) ei11 y hy hxy g1 z hz hyz g2 g3
      by_cases ei12 : x < 207
      · exact verified_fast_12 x hx (by omega) ei12 y hy hxy g1 z hz hyz g2 g3
      exact verified_fast_13 x hx (by omega) hu y hy hxy g1 z hz hyz g2 g3
    · simpa only [heq] using hr
    · simpa only [heq] using hg
  by_cases hbc' : b < c
  · exact go a b c (hsub ha) (hsub (mem_erase.mp hb).2) (hsub (mem_erase.mp hc').2) hab hbc' he
  · have he' : S = {a,c,b} := by rw [he]; ext i; simp [or_comm]
    exact go a c b (hsub ha) (hsub (mem_erase.mp hc').2) (hsub (mem_erase.mp hb).2) hac (by omega) he'

#print axioms anyOutside
#print axioms twoProfiles
#print axioms threeProfiles
end UnionClosedBoundary.EightTwoSeven
