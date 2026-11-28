import FifthCredit

namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- The swap budget is a weighted average over triples. A triple of zero
monomial weight requires no credit. -/
def AggregateSwapBudget (R : Finset V) (x b : V → ℝ) : Prop :=
  let w := fun P : Finset V => ∏ i ∈ R \ P, x i
  12 * (∑ P ∈ R.powersetCard 3, w P) ≤
    ∑ P ∈ R.powersetCard 3, w P * ∑ j ∈ R \ P, b j

theorem product_three_four_aggregate
    (R : Finset V) (x b : V → ℝ) (a : ℝ)
    (credit : ∀ j ∈ R, b j * x j ≤ a)
    (budget : AggregateSwapBudget R x b)
    (nx : ∀ i ∈ R, 0 ≤ x i) :
    3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
      ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  classical
  let w := fun P : Finset V => ∏ i ∈ R \ P, x i
  let g := fun Q : Finset V => a * w Q
  have mono (P : Finset V) (j : V) (hj : j ∈ R \ P) :
      w P * b j ≤ g (insert j P) := by
    have eq : R \ insert j P = (R \ P).erase j := by
      ext i
      simp only [mem_sdiff,mem_insert,not_or,mem_erase]
      tauto
    have e : w P = x j * w (insert j P) := by
      dsimp only [w]
      rw [eq,mul_prod_erase _ _ hj]
    rw [mul_comm (w P),e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (credit j (mem_sdiff.mp hj).1)
      (prod_nonneg fun i hi => nx i (mem_sdiff.mp hi).1)
  change 12 * (∑ P ∈ R.powersetCard 3, w P) ≤ _ at budget
  have agg := sum_le_sum (s := R.powersetCard 3) fun P _ =>
    sum_le_sum (s := R \ P) fun j hj => mono P j hj
  simp_rw [← mul_sum] at agg
  rw [weighted_three_four_double_count R g] at agg
  change 3 * (∑ P ∈ R.powersetCard 3, w P) ≤ ∑ Q ∈ R.powersetCard 4, g Q
  linarith

#print axioms product_three_four_aggregate

/-- A criterion stated directly in terms of the original weights, without
taking reciprocals. It therefore also applies when some weights vanish. -/
theorem weighted_five_aggregate_mass [Fintype V]
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (k l : V) (ne : k ≠ l)
    (b : V → ℝ)
    (credit : ∀ j ≠ k, j ≠ l → b j * x j ≤ x l)
    (budget : AggregateSwapBudget (((univ : Finset V).erase k).erase l) x b) :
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
  apply product_three_four_aggregate R x b (x l) _ budget (fun i _ => nx i)
  intro j hj
  exact credit j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1

#print axioms weighted_five_aggregate_mass

/-- Phan's original degree n−5 inequality for nonuniform nonnegative weights
provided that some asymmetric pair admits sufficient weighted swap credit. -/
theorem phan_fifth_aggregate_credit [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
      IsCore (F.image compl) l {l} ∧
        ∃ b : V → ℝ, (∀ j ≠ k, j ≠ l → b j * x j ≤ x l) ∧
          AggregateSwapBudget (((univ : Finset V).erase k).erase l) x b) :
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
      exact ⟨k,l,ne,hk,hl,weighted_five_aggregate_mass x nx k l ne b hcredit hbudget⟩)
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

#print axioms phan_fifth_aggregate_credit


/-- Complement monomials for a single exceptional coordinate, with all
other weights equal to one. -/
theorem one_exception_mass (R : Finset V) (r : V) (hr : r ∉ R)
    (a : ℝ) (d : ℕ) :
    (∑ P ∈ (insert r R).powersetCard (d+1),
      ∏ i ∈ insert r R \ P, if i = r then a else 1) =
      (Nat.choose R.card d : ℝ) + a * (Nat.choose R.card (d+1) : ℝ) := by
  classical
  let W := (insert r R).powersetCard (d+1)
  let w := fun P : Finset V => ∏ i ∈ insert r R \ P, if i = r then a else 1
  change (∑ P ∈ W, w P) = _
  rw [← sum_filter_add_sum_filter_not W (fun P => r ∈ P) (f := w)]
  rw [show W.filter (fun P => r ∈ P) = (R.powersetCard d).image (insert r) by
    dsimp [W]
    rw [window_mem _ _ (mem_insert_self _ _) d, erase_insert hr],
    show W.filter (fun P => r ∉ P) = R.powersetCard (d+1) by
      dsimp [W]
      rw [window_not_mem, erase_insert hr]]
  rw [sum_image (weighted_swap_insert_injective _ r (fun P hP h =>
    hr ((mem_powersetCard.mp hP).1 h)))]
  have e1 (P : Finset V) : w (insert r P) = 1 := by
    dsimp only [w]
    apply prod_eq_one
    intro i hi
    have hi' : i ≠ r := fun e => (mem_sdiff.mp hi).2 (e ▸ mem_insert_self r P)
    simp [hi']
  have e2 (P : Finset V) (hP : P ∈ R.powersetCard (d+1)) : w P = a := by
    have h : r ∉ P := fun h => hr ((mem_powersetCard.mp hP).1 h)
    have e : insert r R \ P = insert r (R \ P) := by ext i; by_cases hi : i = r <;> simp [hi, h]
    have hr' : r ∉ R \ P := fun h => hr (mem_sdiff.mp h).1
    dsimp only [w]
    rw [e,prod_insert hr']
    have e' : (∏ i ∈ R \ P, if i = r then a else 1) = 1 := by
      apply prod_eq_one
      intro i hi
      have hi' : i ≠ r := fun e => hr (e ▸ (mem_sdiff.mp hi).1)
      simp [hi']
    simp [e']
  simp_rw [e1]
  rw [sum_congr rfl e2]
  simp [card_powersetCard,nsmul_eq_mul,mul_comm]

/-- Fourteen replacements, thirteen of unit weight and one of weight 1/4,
satisfy the aggregate comparison against a unit-weight prerequisite.
A triple containing the light vertex leaves only eleven unit credits,
so no pointwise credit budget can certify this profile. -/
theorem one_quarter_suffices (R : Finset V) (r : V) (hr : r ∉ R)
    (hcard : R.card = 13) :
    let x := fun i : V => if i = r then (1/4 : ℝ) else 1
    3 * (∑ P ∈ (insert r R).powersetCard 3, ∏ i ∈ insert r R \ P, x i) ≤
      ∑ Q ∈ (insert r R).powersetCard 4, ∏ i ∈ insert r R \ Q, x i := by
  classical
  dsimp only
  rw [one_exception_mass R r hr (1/4) 2, one_exception_mass R r hr (1/4) 3, hcard]
  norm_num [Nat.choose]

#print axioms one_quarter_suffices

/-- For positive weights, ratio credits recover the exact mass test,
rather than only a sufficient pointwise bound. -/
theorem aggregate_ratio_iff (R : Finset V) (x : V → ℝ) (a : ℝ)
    (pos : ∀ i ∈ R, 0 < x i) :
    AggregateSwapBudget R x (fun j => a / x j) ↔
      3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
        ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  classical
  let w := fun P : Finset V => ∏ i ∈ R \ P, x i
  let g := fun Q : Finset V => a * w Q
  have swap (P : Finset V) (j : V) (hj : j ∈ R \ P) :
      w P * (a / x j) = g (insert j P) := by
    have eq : R \ insert j P = (R \ P).erase j := by
      ext i
      simp only [mem_sdiff,mem_insert,not_or,mem_erase]
      tauto
    have e : w P = x j * w (insert j P) := by
      dsimp only [w]
      rw [eq,mul_prod_erase _ _ hj]
    have h := (pos j (mem_sdiff.mp hj).1).ne'
    rw [e, mul_comm _ (a / x j), ← mul_assoc, div_mul_cancel₀ _ h]
  have e : (∑ P ∈ R.powersetCard 3, w P * ∑ j ∈ R \ P, a / x j) =
      4 * ∑ Q ∈ R.powersetCard 4, g Q := by
    calc
      _ = ∑ P ∈ R.powersetCard 3, ∑ j ∈ R \ P, g (insert j P) := by
        apply sum_congr rfl
        intro P _
        rw [mul_sum]
        exact sum_congr rfl fun j hj => swap P j hj
      _ = _ := weighted_three_four_double_count R g
  change (12 * (∑ P ∈ R.powersetCard 3, w P) ≤ _) ↔
    (3 * (∑ P ∈ R.powersetCard 3, w P) ≤ ∑ Q ∈ R.powersetCard 4, g Q)
  rw [e]
  constructor <;> intro h <;> linarith

#print axioms aggregate_ratio_iff
end UnionClosedBoundary
