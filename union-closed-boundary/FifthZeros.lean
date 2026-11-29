import FifthAggregate

namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- If every window must contain Z, a four-window has only 4 - |Z|
preimages from the three-windows that can carry nonzero mass. -/
theorem supported_three_four_count
    (R Z : Finset V) (p : ℕ) (hz : Z.card = p) (g : Finset V → ℝ) :
    (∑ P ∈ (R.powersetCard 3).filter (fun P => Z ⊆ P),
      ∑ j ∈ R \ P, g (insert j P)) =
    ((4-p : ℕ) : ℝ) * ∑ Q ∈ (R.powersetCard 4).filter (fun Q => Z ⊆ Q), g Q := by
  classical
  let A := ((R.powersetCard 3).filter (fun P => Z ⊆ P)).sigma (fun P => R \ P)
  let B := ((R.powersetCard 4).filter (fun Q => Z ⊆ Q)).sigma (fun Q => Q \ Z)
  have e : (∑ a ∈ A, g (insert a.2 a.1)) = ∑ b ∈ B, g b.1 := by
    refine sum_nbij' (fun a => ⟨insert a.2 a.1,a.2⟩) (fun b => ⟨b.1.erase b.2,b.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨P,j⟩ h
      obtain ⟨hP,hj⟩ := mem_sigma.mp h
      obtain ⟨hP,hZ⟩ := mem_filter.mp hP
      obtain ⟨sub,hc⟩ := mem_powersetCard.mp hP
      obtain ⟨jr,jp⟩ := mem_sdiff.mp hj
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨jr,sub⟩,by rw [card_insert_of_not_mem jp,hc]⟩,
        hZ.trans (subset_insert _ _)⟩, mem_sdiff.mpr ⟨mem_insert_self _ _,fun hj => jp (hZ hj)⟩⟩
    · rintro ⟨Q,j⟩ h
      obtain ⟨hQ,hj⟩ := mem_sigma.mp h
      obtain ⟨hQ,hZ⟩ := mem_filter.mp hQ
      obtain ⟨sub,hc⟩ := mem_powersetCard.mp hQ
      obtain ⟨jq,jz⟩ := mem_sdiff.mp hj
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans sub,by rw [card_erase_of_mem jq,hc]⟩,?_⟩,
        mem_sdiff.mpr ⟨sub jq,not_mem_erase _ _⟩⟩
      intro i hi
      exact mem_erase.mpr ⟨fun eq => jz (eq ▸ hi),hZ hi⟩
    · rintro ⟨P,j⟩ h
      have hj := (mem_sdiff.mp (mem_sigma.mp h).2).2
      simp [erase_insert hj]
    · rintro ⟨Q,j⟩ h
      have hj := (mem_sdiff.mp (mem_sigma.mp h).2).1
      simp [insert_erase hj]
    · intro a _
      rfl
  simp only [A,B,sum_sigma] at e
  calc
    _ = ∑ Q ∈ (R.powersetCard 4).filter (fun Q => Z ⊆ Q), ∑ _j ∈ Q \ Z, g Q := e
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro Q hQ
      obtain ⟨hQ,hZ⟩ := mem_filter.mp hQ
      rw [sum_const,nsmul_eq_mul,card_sdiff hZ,(mem_powersetCard.mp hQ).2,hz]

/-- A pointwise replacement budget need only apply to triples containing
every zero coordinate in Z, and the double count costs less on that support. -/
theorem product_three_four_zero_credit
    (R Z : Finset V) (sub : Z ⊆ R) (x b : V → ℝ) (a : ℝ)
    (nx : ∀ i ∈ R, 0 ≤ x i) (zero : ∀ i ∈ Z, x i = 0) (size : Z.card ≤ 3)
    (credit : ∀ j ∈ R, b j * x j ≤ a)
    (budget : ∀ P ∈ (R.powersetCard 3).filter (fun P => Z ⊆ P),
      (3 : ℝ) * ((4-Z.card : ℕ) : ℝ) ≤ ∑ j ∈ R \ P, b j) :
    3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
      ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  classical
  let w := fun P : Finset V => ∏ i ∈ R \ P, x i
  let g := fun Q : Finset V => a * w Q
  let c : ℝ := ((4-Z.card : ℕ) : ℝ)
  have pw (P : Finset V) : 0 ≤ w P :=
    prod_nonneg fun i hi => nx i (mem_sdiff.mp hi).1
  have vanishes (P : Finset V) (h : ¬ Z ⊆ P) : w P = 0 := by
    rw [not_subset] at h
    obtain ⟨i,hi,hout⟩ := h
    exact prod_eq_zero (mem_sdiff.mpr ⟨sub hi,hout⟩) (zero i hi)
  have wfilter (d : ℕ) :
      (∑ P ∈ (R.powersetCard d).filter (fun P => Z ⊆ P), w P) =
      ∑ P ∈ R.powersetCard d, w P := by
    apply sum_filter_of_ne
    intro P _ hn
    by_contra h
    exact hn (vanishes P h)
  have gf :
      (∑ Q ∈ (R.powersetCard 4).filter (fun Q => Z ⊆ Q), g Q) =
      ∑ Q ∈ R.powersetCard 4, g Q := by
    simp only [g,← mul_sum,wfilter]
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
    exact mul_le_mul_of_nonneg_right (credit j (mem_sdiff.mp hj).1) (pw _)
  have each (P : Finset V) (hP : P ∈ (R.powersetCard 3).filter (fun P => Z ⊆ P)) :
      (3*c) * w P ≤ ∑ j ∈ R \ P, g (insert j P) := by
    calc
      _ ≤ (∑ j ∈ R \ P, b j) * w P := mul_le_mul_of_nonneg_right (budget P hP) (pw P)
      _ = _ := by rw [sum_mul]
      _ ≤ _ := sum_le_sum fun j hj => by simpa only [mul_comm (b j)] using mono P j hj
  have all := sum_le_sum each
  rw [← mul_sum,supported_three_four_count R Z _ rfl g,wfilter,gf] at all
  change (3*c) * (∑ P ∈ R.powersetCard 3, w P) ≤ c * ∑ Q ∈ R.powersetCard 4, g Q at all
  have cpos : 0 < c := by
    dsimp only [c]
    have h : 0 < 4-Z.card := by omega
    exact_mod_cast h
  rw [mul_comm (3 : ℝ) c,mul_assoc] at all
  exact le_of_mul_le_mul_left all cpos

#print axioms supported_three_four_count
#print axioms product_three_four_zero_credit
theorem weighted_five_mass_of_product [Fintype V]
    (x : V → ℝ)
    (k l : V) (ne : k ≠ l)
    (mass :
      let R := ((univ : Finset V).erase k).erase l
      3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
        ∑ Q ∈ R.powersetCard 4, x l * ∏ i ∈ R \ Q, x i) :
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
  exact mass

/-- With p supported zero coordinates, it suffices to have 15 - 4p
other coordinates no heavier than the prerequisite. -/
theorem product_three_four_zero_domination
    (R Z : Finset V) (sub : Z ⊆ R) (x : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (nx : ∀ i ∈ R, 0 ≤ x i) (zero : ∀ i ∈ Z, x i = 0) (size : Z.card ≤ 3)
    (many : 15 - 4*Z.card ≤ ((R \ Z).filter fun i => x i ≤ a).card) :
    3 * (∑ P ∈ R.powersetCard 3, ∏ i ∈ R \ P, x i) ≤
      ∑ Q ∈ R.powersetCard 4, a * ∏ i ∈ R \ Q, x i := by
  classical
  let E := (R \ Z).filter fun i => x i ≤ a
  let b := fun j => if j ∈ E then (1 : ℝ) else 0
  apply product_three_four_zero_credit R Z sub x b a nx zero size
  · intro j _
    by_cases hj : j ∈ E
    · simpa [b,hj] using (mem_filter.mp hj).2
    · simpa [b,hj] using ha
  · intro P hP
    obtain ⟨hP,zp⟩ := mem_filter.mp hP
    have hp : P.card = 3 := (mem_powersetCard.mp hP).2
    have hsub : E \ P ⊆ R \ P := fun j hj =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hj).1).1).1,
        (mem_sdiff.mp hj).2⟩
    have he : E \ (P \ Z) = E \ P := by
      ext i
      by_cases hi : i ∈ E
      · have hz := (mem_sdiff.mp (mem_filter.mp hi).1).2
        simp [hi,hz]
      · simp [hi]
    have c := card_le_card_sdiff_add_card (s := E) (t := P \ Z)
    rw [he,card_sdiff zp,hp] at c
    have enough : 3 * (4-Z.card) ≤ (E \ P).card := by
      change 15 - 4*Z.card ≤ E.card at many
      omega
    have hreal : 3 * ((4-Z.card : ℕ) : ℝ) ≤ ((E \ P).card : ℝ) := by
      exact_mod_cast enough
    have subsetSum : (∑ j ∈ E \ P, b j) ≤ ∑ j ∈ R \ P, b j :=
      sum_le_sum_of_subset_of_nonneg hsub (by intro j _ _; dsimp [b]; split <;> norm_num)
    refine le_trans hreal ?_
    refine le_trans ?_ subsetSum
    have e : (∑ j ∈ E \ P, b j) = ∑ _j ∈ E \ P, (1 : ℝ) := by
      apply sum_congr rfl
      intro j hj
      simp [b,(mem_sdiff.mp hj).1]
    simp [e,sum_const,nsmul_eq_mul]

#print axioms product_three_four_zero_domination

/-- The exact fifth-degree inequality with the reduced replacement threshold. -/
theorem phan_fifth_zero_domination [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
      IsCore (F.image compl) l {l} ∧
        let R := ((univ : Finset V).erase k).erase l
        ∃ Z : Finset V, Z ⊆ R ∧ Z.card ≤ 3 ∧ (∀ j ∈ Z, x j = 0) ∧
          15 - 4*Z.card ≤ ((R \ Z).filter fun j => x j ≤ x l).card) :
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
      obtain ⟨k,l,ne,hk,hl,Z,hs,hsize,hzero,hmany⟩ := light h
      refine ⟨k,l,ne,hk,hl,weighted_five_mass_of_product x k l ne ?_⟩
      exact product_three_four_zero_domination _ Z hs x (x l) (nx l)
        (fun j _ => nx j) hzero hsize hmany)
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

#print axioms weighted_five_mass_of_product
#print axioms phan_fifth_zero_domination
end UnionClosedBoundary
