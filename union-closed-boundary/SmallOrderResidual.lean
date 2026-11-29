import SmallOrderBlocks
import FifthGroupUniform

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Exact reduction of the uniform five-window inequality to bounded
rooted stars and mutual blocks. The disjunct on the left covers all
cases not represented by the normalized residual certificates. -/
theorem fifth_uniform_or_small_core_blocks [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C) :
    (∃ k : V, 0 ≤ ∑ T ∈ (univ : Finset V).powersetCard 5,
      if k ∈ T then balance C k T else 0) ∨
    ∃ K : V → Finset V, (∀ i, IsCore C i (K i)) ∧
      (∀ i, (K i).card ≤ 3) ∧
      (∀ i j, (K i).card = 3 → j ∈ K i → K j = K i) ∧
      (∀ r, K r = {r} → (univ.filter (fun i => i ≠ r ∧ K i = {i,r})).card ≤ 2) ∧
      (∃ i r, i ≠ r ∧ K i = {i,r} ∧ K r = {r}) := by
  classical
  let W := (univ : Finset V).powersetCard 5
  have sz (T : Finset V) (hT : T ∈ W) : T.card ≤ 5 := (mem_powersetCard.mp hT).2.le
  have point (k : V) (good : ∀ T ∈ W, (omits C k T).card ≤ (contains C k T).card) :
      0 ≤ ∑ T ∈ W, if k ∈ T then balance C k T else 0 := by
    apply sum_nonneg
    intro T hT
    split
    · apply sub_nonneg.mpr
      exact_mod_cast good T hT
    · exact le_rfl
  by_cases occ : ∀ k : V, ∃ S ∈ C, k ∈ S
  · choose K core using fun k => core_exists cl k (occ k)
    obtain ⟨a,_,maxK⟩ := (univ : Finset V).exists_max_image (fun k => (K k).card) univ_nonempty
    by_cases big : 4 ≤ (K a).card
    · exact Or.inl ⟨a,point a (fun T hT => fifth_of_large_core C bot K core a
        (fun j => maxK j (mem_univ _)) big T (sz T hT))⟩
    have up (j : V) : (K j).card ≤ 3 := by have b := maxK j (mem_univ j); omega
    by_cases branch : ∃ i j : V, (K i).card = 3 ∧ j ∈ K i ∧ K j ≠ K i
    · obtain ⟨i,j,hi,hji,hne⟩ := branch
      exact Or.inl ⟨i,point i (fun T hT => fifth_of_asymmetric_max_core C bot K core i
        (fun u => (up u).trans hi.ge) hi.ge j hji hne T (sz T hT))⟩
    have sym3 (i j : V) (i3 : (K i).card = 3) (ji : j ∈ K i) : K j = K i := by
      by_contra ne
      exact branch ⟨i,j,i3,ji,ne⟩
    by_cases sym : ∀ i j : V, j ∈ K i → K j = K i
    · obtain ⟨k,hk⟩ := fifth_of_symmetric_cores C bot cl K core sym W sz
        (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      exact Or.inl ⟨k,by simpa only [one_mul] using hk⟩
    let deps (r : V) := (univ : Finset V).filter (fun i => i ≠ r ∧ K i = {i,r})
    by_cases many : ∃ l, K l = {l} ∧ 3 ≤ (deps l).card
    · obtain ⟨l,single,three⟩ := many
      let P := deps l
      have pn : P.Nonempty := card_pos.mp (show 0 < P.card from by change 3 ≤ P.card at three; omega)
      have lp : l ∉ P := by simp [P,deps]
      have dep (k : V) (hk : k ∈ P) : K k = {k,l} := (mem_filter.mp hk).2.2
      have out (i : V) (ip : i ∉ P) (il : i ≠ l) (k : V) (kp : k ∈ P) : k ∉ K i := by
        intro km
        have ik : i ≠ k := fun e => ip (e.symm ▸ kp)
        have inc := (core k).2.2 _ (core i).1 km
        have ni : i ∉ K k := by simp [dep k kp,ik,il]
        have h := card_le_card (insert_subset_iff.mpr ⟨(core i).2.1,inc⟩)
        rw [card_insert_of_not_mem ni,dep k kp,card_pair (mem_filter.mp kp).2.1] at h
        have uc := up i
        have same := sym3 i k (by omega) km
        exact ni (same ▸ (core i).2.1)
      obtain ⟨k,_,hk⟩ := dependent_group_weighted C bot K core P pn l lp single dep out
        W sz (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        (uniform_dependent_group_budget P l lp three 1 zero_le_one)
      exact Or.inl ⟨k,by simpa only [one_mul] using hk⟩
    have cap (l : V) (single : K l = {l}) : (deps l).card ≤ 2 := by
      by_contra h
      exact many ⟨l,single,by omega⟩
    obtain ⟨k,ns⟩ := not_forall.mp sym
    obtain ⟨l,hs⟩ := not_forall.mp ns
    have kl := _root_.not_imp.mp hs
    rcases small_core_block_shape C K core up sym3 k with h | asym | ⟨_,all⟩
    · have eq : l = k := by simpa [h] using kl.1
      exact (kl.2 (by rw [eq])).elim
    · exact Or.inr ⟨K,core,up,sym3,cap,k,asym⟩
    · exact (kl.2 (all l kl.1)).elim
  · obtain ⟨k,nk⟩ := not_forall.mp occ
    refine Or.inl ⟨k,point k fun T _ => ?_⟩
    have eq : omits C k T = ∅ := eq_empty_iff_forall_not_mem.mpr fun S hS =>
      nk ⟨S,(mem_filter.mp hS).1,(mem_filter.mp hS).2.2⟩
    simp [eq]

#print axioms fifth_uniform_or_small_core_blocks
end UnionClosedBoundary
