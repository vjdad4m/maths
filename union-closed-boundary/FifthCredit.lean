import FifthSwap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- Count each enlarged set once for each of its elements. -/
private theorem weighted_three_four_double_count (R : Finset V) (g : Finset V → ℝ) :
    (∑ P ∈ R.powersetCard 3, ∑ j ∈ R \ P, g (insert j P)) =
      4 * ∑ Q ∈ R.powersetCard 4, g Q := by
  classical
  let A := (R.powersetCard 3).sigma (fun P => R \ P)
  let B := (R.powersetCard 4).sigma (fun Q => Q)
  have e : (∑ a ∈ A, g (insert a.2 a.1)) = ∑ b ∈ B, g b.1 := by
    refine sum_nbij' (fun a => ⟨insert a.2 a.1,a.2⟩) (fun b => ⟨b.1.erase b.2,b.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨P,j⟩ h
      obtain ⟨hP,hj⟩ := mem_sigma.mp h
      obtain ⟨sub,hc⟩ := mem_powersetCard.mp hP
      obtain ⟨jr,jp⟩ := mem_sdiff.mp hj
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨jr,sub⟩,
        by rw [card_insert_of_not_mem jp,hc]⟩,mem_insert_self _ _⟩
    · rintro ⟨Q,j⟩ h
      obtain ⟨hQ,hj⟩ := mem_sigma.mp h
      obtain ⟨sub,hc⟩ := mem_powersetCard.mp hQ
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub,
        by rw [card_erase_of_mem hj,hc]⟩,mem_sdiff.mpr ⟨sub hj,not_mem_erase _ _⟩⟩
    · rintro ⟨P,j⟩ h
      have hj := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [erase_insert hj]
    · rintro ⟨Q,j⟩ h
      have hj := (mem_sigma.mp h).2
      simp [insert_erase hj]
    · intro a _
      rfl
  simp only [A,B,sum_sigma] at e
  calc
    _ = ∑ Q ∈ R.powersetCard 4, ∑ _j ∈ Q, g Q := e
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro Q hQ
      simp [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hQ).2]

/-- Distribute the swap credit unevenly over the replacement coordinates.
The budget is valid even for vanishing original weights. -/
theorem product_three_four_credit
    (R : Finset V) (x b : V → ℝ) (a : ℝ)
    (nx : ∀ i ∈ R, 0 ≤ x i)
    (credit : ∀ j ∈ R, b j * x j ≤ a)
    (budget : ∀ P ∈ R.powersetCard 3, 12 ≤ ∑ j ∈ R \ P, b j) :
    3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
      ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  classical
  let w := fun P : Finset V => ∏ i ∈ R \ P, x i
  let g := fun Q : Finset V => a * w Q
  have pw (P : Finset V) : 0 ≤ w P :=
    prod_nonneg fun i hi => nx i (mem_sdiff.mp hi).1
  have mono (P : Finset V) (j : V) (hj : j ∈ R \ P) :
      b j * w P ≤ g (insert j P) := by
    have eq : R \ insert j P = (R \ P).erase j := by
      ext i
      simp only [mem_sdiff,mem_insert,not_or,mem_erase]
      tauto
    have e : w P = x j * w (insert j P) := by
      dsimp only [w]
      rw [eq,mul_prod_erase _ _ hj]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (credit j (mem_sdiff.mp hj).1) (pw _)
  have localBound (P : Finset V) (hP : P ∈ R.powersetCard 3) :
      12 * w P ≤ ∑ j ∈ R \ P, g (insert j P) := by
    calc
      _ ≤ (∑ j ∈ R \ P, b j) * w P := mul_le_mul_of_nonneg_right (budget P hP) (pw P)
      _ = ∑ j ∈ R \ P, b j * w P := by rw [sum_mul]
      _ ≤ ∑ j ∈ R \ P, g (insert j P) := sum_le_sum fun j hj => mono P j hj
  have agg := sum_le_sum localBound
  rw [← mul_sum,weighted_three_four_double_count R g] at agg
  change 3 * (∑ P ∈ R.powersetCard 3, w P) ≤ ∑ Q ∈ R.powersetCard 4, g Q
  linarith

#print axioms product_three_four_credit

private theorem weighted_swap_insert_injective (A : Finset (Finset V)) (k : V)
    (no : ∀ T ∈ A, k ∉ T) : Set.InjOn (insert k) (↑A : Set (Finset V)) := by
  intro S hs T ht e
  have er (U : Finset V) (hu : k ∉ U) : (insert k U).erase k = U := erase_insert hu
  simpa only [er S (no S hs), er T (no T ht)] using congrArg (erase · k) e

/-- A criterion stated directly in terms of the original weights, without
taking reciprocals. It therefore also applies when some weights vanish. -/
theorem weighted_five_credit_mass [Fintype V]
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (k l : V) (ne : k ≠ l)
    (b : V → ℝ)
    (credit : ∀ j ≠ k, j ≠ l → b j * x j ≤ x l)
    (budget : ∀ P ∈ (((univ : Finset V).erase k).erase l).powersetCard 3,
      12 ≤ ∑ j ∈ (((univ : Finset V).erase k).erase l) \ P, b j) :
    let W := (univ : Finset V).powersetCard 5
    let w := fun T : Finset V => ∏ i ∈ Tᶜ, x i
    3 * (∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T), w T)
      ≤ ∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), w T := by
  classical
  dsimp only
  let U := (univ : Finset V).erase k
  let R := U.erase l
  have lu : l ∈ U := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have noU (T : Finset V) (hT : T ∈ U.powersetCard 4) : k ∉ T :=
    fun h => not_mem_erase _ _ ((mem_powersetCard.mp hT).1 h)
  have e₁ (P : Finset V) : (insert k (insert l P))ᶜ = R \ P := by
    ext i
    simp only [R,U,mem_compl,mem_insert,not_or,mem_sdiff,mem_erase,mem_univ,and_true]
    tauto
  have e₂ (Q : Finset V) (hQ : Q ∈ R.powersetCard 4) :
      (insert k Q)ᶜ = insert l (R \ Q) := by
    have lk : l ∉ Q := fun h => not_mem_erase _ _ ((mem_powersetCard.mp hQ).1 h)
    ext i
    by_cases e : i = l
    · subst i; simp [ne.symm,lk]
    · simp only [R,U,mem_compl,mem_insert,not_or,mem_sdiff,mem_erase,mem_univ,and_true,e,false_or]
      tauto
  have hinit : ((univ : Finset V).powersetCard 5).filter (fun T => k ∈ T) =
      (U.powersetCard 4).image (insert k) := window_mem _ _ (mem_univ k) 4
  rw [hinit,filter_image,filter_image]
  simp only [Function.comp_apply,mem_insert,ne.symm,false_or]
  rw [sum_image (weighted_swap_insert_injective _ k (fun T hT => noU T (mem_filter.mp hT).1)),
    sum_image (weighted_swap_insert_injective _ k (fun T hT => noU T (mem_filter.mp hT).1)),
    window_mem U l lu 3, window_not_mem U l 4,
    sum_image (weighted_swap_insert_injective _ l (fun _ hT h => not_mem_erase _ _ ((mem_powersetCard.mp hT).1 h)))]
  simp_rw [e₁]
  have et : (∑ Q ∈ R.powersetCard 4, ∏ i ∈ (insert k Q)ᶜ, x i) =
      ∑ Q ∈ R.powersetCard 4, x l * ∏ i ∈ R \ Q, x i := by
    apply sum_congr rfl
    intro Q hQ
    rw [e₂ Q hQ,prod_insert (fun h => not_mem_erase _ _ (mem_sdiff.mp h).1)]
  rw [et]
  apply product_three_four_credit R x b (x l) (fun i _ => nx i) _ budget
  intro j hj
  exact credit j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1

#print axioms weighted_five_credit_mass

/-- Phan's original degree n−5 inequality for nonuniform nonnegative weights
provided that some asymmetric pair admits sufficient weighted swap credit. -/
theorem phan_fifth_weight_credit [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
      IsCore (F.image compl) l {l} ∧
        ∃ b : V → ℝ, (∀ j ≠ k, j ≠ l → b j * x j ≤ x l) ∧
          (∀ P ∈ (((univ : Finset V).erase k).erase l).powersetCard 3,
            12 ≤ ∑ j ∈ (((univ : Finset V).erase k).erase l) \ P, b j)) :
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
      obtain ⟨k,l,ne,hk,hl,b,hcredit,hbudget⟩ := light h
      exact ⟨k,l,ne,hk,hl,weighted_five_credit_mass x nx k l ne b hcredit hbudget⟩)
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

#print axioms phan_fifth_weight_credit

/-- For positive weights the natural credit of a replacement is its
weight ratio. Thus a few especially light vertices can pay for several
unit-credit replacements. -/
theorem product_three_four_ratio
    (R : Finset V) (x : V → ℝ) (a : ℝ)
    (pos : ∀ i ∈ R, 0 < x i)
    (budget : ∀ P ∈ R.powersetCard 3, 12 ≤ ∑ j ∈ R \ P, a / x j) :
    3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
      ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  apply product_three_four_credit R x (fun j => a / x j) a
    (fun i hi => (pos i hi).le) _ budget
  intro j hj
  rw [div_mul_cancel₀ _ (pos j hj).ne']

/-- Nine weights at most half the prerequisite's weight suffice, instead of
the fifteen required by the unit-credit swap argument. -/
theorem product_three_four_half
    (R : Finset V) (x : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (nx : ∀ i ∈ R, 0 ≤ x i)
    (many : 9 ≤ (R.filter fun i => x i ≤ a / 2).card) :
    3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
      ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  classical
  let E := R.filter fun i => x i ≤ a / 2
  let b := fun j => if j ∈ E then (2 : ℝ) else 0
  apply product_three_four_credit R x b a nx
  · intro j _
    by_cases hj : j ∈ E
    · have e := (mem_filter.mp hj).2
      simp only [b, if_pos hj]
      linarith
    · simpa [b, hj] using ha
  · intro P hP
    have sub : E \ P ⊆ R \ P := by
      intro j hj
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hj).1).1, (mem_sdiff.mp hj).2⟩
    have c := card_le_card_sdiff_add_card (s := E) (t := P)
    have cp := (mem_powersetCard.mp hP).2
    have enough : 6 ≤ (E \ P).card := by change 9 ≤ E.card at many; omega
    have hr : (6 : ℝ) ≤ (E \ P).card := by exact_mod_cast enough
    have hsub : (∑ j ∈ E \ P, b j) ≤ ∑ j ∈ R \ P, b j :=
      sum_le_sum_of_subset_of_nonneg sub (by intro j _ _; dsimp [b]; split <;> norm_num)
    refine le_trans ?_ hsub
    calc
      12 ≤ ((E \ P).card : ℝ) * 2 := by linarith
      _ = ∑ j ∈ E \ P, b j := by
        simp only [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro j hj
        simp [b, (mem_sdiff.mp hj).1]

#print axioms product_three_four_ratio
#print axioms product_three_four_half
end UnionClosedBoundary
