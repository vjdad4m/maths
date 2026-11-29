import CardinalitySeven

namespace UnionClosedBoundary

open Finset
variable {V : Type*} [DecidableEq V]

/-- On eight elements with no singleton or pair, charge each triple eleven
and each four-set four. The top member pays fifty-six after the empty set. -/
theorem cardinalityWeighted_eight_rank_budget (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hne : U.Nonempty) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hfew : 11 * (F.filter (fun A => A.card = 3)).card +
      4 * (F.filter (fun A => A.card = 4)).card ≤ 56) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w : Finset V → ℤ := fun A => ∑ k ∈ U, contribution k A
  have wtop : w U = (U.card : ℤ) * U.card := by
    dsimp [w]
    simp [sum_contribution U U (Subset.rfl)]
  have wempty : w ∅ = -(U.card : ℤ) := by
    dsimp [w]
    simp [sum_contribution U ∅ (empty_subset U)]
  let q : Finset V → ℤ := fun A => w A + (if A.card = 3 then 11 else 0) + (if A.card = 4 then 4 else 0)
  let L := insert U (F.filter (fun A => A = ∅))
  have hLF : L ⊆ F := by
    intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact htop
    · exact (mem_filter.mp ha).1
  have hrest (A : Finset V) (ha : A ∈ F) (hnL : A ∉ L) : 0 ≤ q A := by
    have ne : A.Nonempty := by
      by_contra hn
      exact hnL (mem_insert_of_mem (mem_filter.mpr ⟨ha, not_nonempty_iff_eq_empty.mp hn⟩))
    have h3 := hshort A ha ne
    have hle : A.card ≤ 8 := hU ▸ card_le_card (hsub A ha)
    dsimp [q, w]
    rw [sum_contribution U A (hsub A ha)]
    rw [hU]
    rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega)
      with hj | hj | hj | hj | hj | hj <;> rw [hj] <;> decide
  have hj : 56 ≤ ∑ A ∈ L, q A := by
    have qt : q U = 64 := by simp [q,wtop,hU]
    have qe : q ∅ = -8 := by simp [q,wempty,hU]
    have hh : U ∉ F.filter (fun A => A = ∅) := by simp [hne.ne_empty]
    rw [show L = insert U (F.filter (fun A => A = ∅)) by rfl,sum_insert hh,qt]
    by_cases he : (∅ : Finset V) ∈ F
    · have ee : F.filter (fun A => A = ∅) = {∅} := by
        ext A; simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
        rintro rfl; exact he
      rw [ee,sum_singleton,qe]
      decide
    · have ee : F.filter (fun A => A = ∅) = ∅ := by
        ext A
        simp only [mem_filter,notMem_empty,iff_false]
        rintro ⟨h,rfl⟩
        exact he h
      rw [ee,sum_empty,add_zero]
      decide
  have hpaid : 56 ≤ ∑ A ∈ F, q A :=
    hj.trans (sum_le_sum_of_subset_of_nonneg hLF hrest)
  have hc (j : ℕ) (v : ℤ) :
      (∑ A ∈ F, (if A.card = j then v else 0)) =
        (F.filter (fun A => A.card = j)).card * v := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
  have htax :
      (∑ A ∈ F, (if A.card = 3 then (11 : ℤ) else 0)) +
      (∑ A ∈ F, (if A.card = 4 then (4 : ℤ) else 0)) ≤ 56 := by
    rw [hc, hc, mul_comm _ (11 : ℤ), mul_comm _ (4 : ℤ)]
    exact_mod_cast hfew
  have htotal : 0 ≤ ∑ A ∈ F, w A := by
    simp only [q, sum_add_distrib] at hpaid
    omega
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  by_contra h
  have hneg : ∀ k ∈ U, score F k < 0 := by
    intro k _
    exact lt_of_not_ge (fun hk => h ⟨k,(score_nonneg_iff F k).1 hk⟩)
  exact (not_lt_of_ge hsum) (sum_neg hneg hne)

#print axioms cardinalityWeighted_eight_rank_budget


end UnionClosedBoundary
