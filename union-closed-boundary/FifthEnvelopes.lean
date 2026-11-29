import FifthZeros
import SymmetricWeights

namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- For the fifth-degree comparison, a positive upper envelope for the
replacement weights suffices whenever it passes the exact mass test. -/
theorem phan_fifth_positive_envelope [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
      IsCore (F.image compl) l {l} ∧
        let R := ((univ : Finset V).erase k).erase l
        ∃ y : V → ℝ,
          (∀ i ∈ R, 0 < x i ∧ x i ≤ y i) ∧
          (3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, y i) ≤
            ∑ Q ∈ R.powersetCard 4, x l * ∏ i ∈ R \ Q, y i)) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  apply phan_of_coefficients F m x
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  have closed : InterClosed (F.image compl) := by
    intro S hS T hT
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ B,cl A hA B hB,compl_union A B⟩
  let W := (univ : Finset V).powersetCard m
  have eq : W.image compl = (univ : Finset V).powersetCard 5 := by
    ext T
    constructor
    · intro ht
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      rw [card_compl,(mem_powersetCard.mp hB).2]
      omega
    · intro ht
      refine mem_image.mpr ⟨Tᶜ,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,compl_compl _⟩
      rw [card_compl,(mem_powersetCard.mp ht).2]
      omega
  obtain ⟨k,hk⟩ := fifth_of_some_asymmetric_pair_mass (F.image compl) bot closed
    ((univ : Finset V).powersetCard 5) (fun _ hT => (mem_powersetCard.mp hT).2.le)
    (fun T => ∏ i ∈ Tᶜ, x i) (fun _ _ => prod_nonneg fun i _ => nx i)
    (fun h => by
      obtain ⟨k,l,ne,hk,hl,y,hxy,hmass⟩ := light h
      refine ⟨k,l,ne,hk,hl,weighted_five_mass_of_product x k l ne ?_⟩
      exact UnionClosedWeights.product_three_four_downward _ x y (x l)
        (fun i hi => (hxy i hi).1) (fun i hi => (hxy i hi).2) hmass)
  rw [← eq,Finset.sum_image (fun _ _ _ _ e => compl_injective e)] at hk
  refine ⟨k,sub_nonneg.mp ?_⟩
  rw [← sum_sub_distrib]
  convert hk using 1
  apply sum_congr rfl
  intro B _
  rw [← mul_sub,compl_compl]
  by_cases b : k ∈ B
  · have a0 : absent F k B = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
      (mem_filter.mp ha).2.2 ((mem_filter.mp ha).2.1 b)
    have p0 : present F k B = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
      (mem_filter.mp ha).2.2.2 b
    simp [a0,p0,b]
  · simp [b,balance,count_present F k B b,count_absent]

/-- A concrete envelope: thirteen unit bounds and one bound of one quarter
already pay the product swap cost against a unit-weight prerequisite. -/
theorem one_quarter_envelope (R : Finset V) (r : V) (hr : r ∉ R)
    (hcard : R.card = 13) (x : V → ℝ)
    (hx : ∀ i ∈ insert r R, 0 < x i ∧ x i ≤ if i = r then (1/4 : ℝ) else 1) :
    3 * (∑ P ∈ (insert r R).powersetCard 3, ∏ i ∈ insert r R \ P, x i) ≤
      ∑ Q ∈ (insert r R).powersetCard 4, ∏ i ∈ insert r R \ Q, x i := by
  simpa only [one_mul] using
    (UnionClosedWeights.product_three_four_downward (insert r R) x
      (fun i => if i = r then (1/4 : ℝ) else 1) 1
      (fun i hi => (hx i hi).1) (fun i hi => (hx i hi).2)
      (by simpa only [one_mul] using one_quarter_suffices R r hr hcard))

#print axioms phan_fifth_positive_envelope
#print axioms one_quarter_envelope
end UnionClosedBoundary
