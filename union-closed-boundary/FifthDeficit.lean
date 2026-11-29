import FifthProduct

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A saturated five-window contains every pattern between the pair and
the full window. -/
def SaturatedPair (C : Finset (Finset V)) (k l : V) (T : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ T → k ∈ S → l ∈ S → S ∈ C

/-- At a maximal deficit, all eight pair-containing patterns occur,
and exactly five patterns avoid the first member of the pair. -/
theorem asymmetric_five_worst
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (T : Finset V) (sz : T.card ≤ 5) (kt : k ∈ T) (lt : l ∈ T)
    (worst : (contains C k T).card + 3 ≤ (omits C k T).card) :
    T.card = 5 ∧ (contains C k T).card = 5 ∧ (omits C k T).card = 8 ∧
      SaturatedPair C k l T ∧
      (∀ i ∈ (T.erase k).erase l, K i ⊆ ({i,l} : Finset V)) ∧
      contains C k T = insert ∅ (insert ({l} : Finset V) (((T.erase k).erase l).image K)) := by
  classical
  let U := (T.erase k).erase l
  let R := (U.filter (fun i => K i ⊆ T)).image K
  obtain ⟨rle, upper, lower⟩ :=
    asymmetric_five_count_bounds C bot K core k l ne pair single out T sz kt lt
  change R.card ≤ 3 at rle
  change (omits C k T).card ≤ 2 ^ R.card at upper
  change R.card + 2 ≤ (contains C k T).card at lower
  have rfull : R.card = 3 := by
    by_contra h
    have lt3 : R.card < 3 := by omega
    interval_cases e : R.card <;> simp [e] at upper lower <;> omega
  rw [rfull] at upper lower
  have om8 : (omits C k T).card = 8 := by norm_num at upper lower; omega
  have co5 : (contains C k T).card = 5 := by omega
  have rr : R.card ≤ U.card := card_image_le.trans (card_le_card (filter_subset _ _))
  have lt' : l ∈ T.erase k := mem_erase.mpr ⟨ne.symm,lt⟩
  have uc : U.card = T.card - 2 := by
    simp only [U,card_erase_of_mem kt,card_erase_of_mem lt']
    omega
  have tc : T.card = 5 := by omega
  have u3 : U.card = 3 := by omega
  let f := fun S : Finset V => insert k (insert l S)
  let Q := U.powerset.image f
  have uj {S : Finset V} (h : S ∈ U.powerset) : k ∉ S ∧ l ∉ S := by
    have sub := mem_powerset.mp h
    exact ⟨fun h => (mem_erase.mp (mem_erase.mp (sub h)).2).1 rfl,
      fun h => (mem_erase.mp (sub h)).1 rfl⟩
  have decomp {S : Finset V} (ks : k ∈ S) (ls : l ∈ S) :
      f ((S.erase k).erase l) = S := by
    dsimp [f]
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,ls⟩),insert_erase ks]
  have occurs {S : Finset V} (sub : S ⊆ T) (ks : k ∈ S) (ls : l ∈ S) : S ∈ Q := by
    apply mem_image.mpr
    refine ⟨(S.erase k).erase l,mem_powerset.mpr ?_,decomp ks ls⟩
    intro i hi
    have hl := mem_erase.mp hi
    have hk := mem_erase.mp hl.2
    exact mem_erase.mpr ⟨hl.1,mem_erase.mpr ⟨hk.1,sub hk.2⟩⟩
  have sub : omits C k T ⊆ Q := by
    intro S hS
    obtain ⟨sc,st,sk⟩ := mem_filter.mp hS
    have p := (core k).2.2 S sc sk
    rw [pair] at p
    exact occurs st sk (p (by simp))
  have qc : Q.card = 8 := by
    have injective : Set.InjOn f (↑(U.powerset) : Set (Finset V)) := by
      intro A ha B hb e
      obtain ⟨ak,al⟩ := uj ha
      obtain ⟨bk,bl⟩ := uj hb
      have erase_f (S : Finset V) (hk : k ∉ S) (hl : l ∉ S) :
          ((f S).erase k).erase l = S := by
        dsimp [f]
        rw [erase_insert (by simp [ne,hk]),erase_insert hl]
      simpa only [erase_f A ak al, erase_f B bk bl] using congrArg (fun S : Finset V => (S.erase k).erase l) e
    rw [show Q = U.powerset.image f from rfl,card_image_of_injOn injective,card_powerset,u3]
    decide
  have eq : omits C k T = Q := eq_of_subset_of_card_le sub (by omega)
  have sat : SaturatedPair C k l T := by
    intro S st sk sl
    have hq := occurs st sk sl
    rw [← eq] at hq
    exact (mem_filter.mp hq).1
  have cores : ∀ i ∈ U, K i ⊆ ({i,l} : Finset V) := by
    intro i hi
    obtain ⟨il,hi'⟩ := mem_erase.mp hi
    obtain ⟨ik,it⟩ := mem_erase.mp hi'
    have member : insert k ({i,l} : Finset V) ∈ C := sat _
      (insert_subset_iff.mpr ⟨kt,by
        intro j hj
        simp only [mem_insert,mem_singleton] at hj
        exact hj.elim (fun e => e ▸ it) (fun e => e ▸ lt)⟩)
      (by simp) (by simp)
    have coreSub := (core i).2.2 _ member (by simp)
    intro j hj
    have h := coreSub hj
    exact (mem_insert.mp h).resolve_left (fun e => out i ik il (e ▸ hj))
  refine ⟨tc,co5,om8,sat,cores,?_⟩
  have Usub : U ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have Avail (i : V) (hi : i ∈ U) : K i ⊆ T :=
    (cores i hi).trans (insert_subset_iff.mpr ⟨Usub hi,singleton_subset_iff.mpr lt⟩)
  have re : R = U.image K := by
    dsimp only [R]
    rw [filter_true_of_mem Avail]
  have rsub : R ⊆ contains C k T := by
    rw [re]
    intro S hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    have il := (mem_erase.mp hi).1
    have ik := (mem_erase.mp (mem_erase.mp hi).2).1
    exact mem_filter.mpr ⟨(core i).1,Avail i hi,out i ik il⟩
  have emptyNot : (∅ : Finset V) ∉ R := by
    rw [re]
    rintro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact not_mem_empty i (eq ▸ (core i).2.1)
  have singNot : ({l} : Finset V) ∉ R := by
    rw [re]
    rintro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact (mem_erase.mp hi).1 (mem_singleton.mp (eq ▸ (core i).2.1))
  have emptyNot' : (∅ : Finset V) ∉ insert ({l} : Finset V) R := by
    simp [emptyNot,Ne.symm (singleton_ne_empty l)]
  have ee : (∅ : Finset V) ∈ contains C k T := mem_filter.mpr
    ⟨bot,empty_subset _,not_mem_empty _⟩
  have sl : ({l} : Finset V) ∈ contains C k T := mem_filter.mpr
    ⟨single ▸ (core l).1,singleton_subset_iff.mpr lt,by simpa using ne⟩
  have ineq := insert_subset_iff.mpr ⟨ee,insert_subset_iff.mpr ⟨sl,rsub⟩⟩
  rw [← re]
  exact (eq_of_subset_of_card_le ineq (by
    rw [card_insert_of_not_mem emptyNot',card_insert_of_not_mem singNot,rfull,co5])).symm

#print axioms asymmetric_five_worst

open scoped Classical in
def RefinedPairBudget (C : Finset (Finset V)) (k l : V)
    (W : Finset (Finset V)) (w : Finset V → ℝ) : Prop :=
  let A := (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T)
  2 * (∑ T ∈ A.filter (fun T => 6 ≤ (omits C k T).card), w T) +
    (∑ T ∈ A.filter (fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5), w T) ≤
  ∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), w T

open scoped Classical in
/-- The first two units of loss are charged only to windows with six or
more omissions. The third unit is charged only to saturated windows
with exactly five patterns avoiding k. -/
theorem asymmetric_five_weighted_refined
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : RefinedPairBudget C k l W w) :
    0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  classical
  let A := W.filter (fun T => k ∈ T)
  let B := A.filter (fun T => l ∈ T)
  let D := A.filter (fun T => l ∉ T)
  let dense := fun T => 6 ≤ (omits C k T).card
  let heavy := fun T => SaturatedPair C k l T ∧ (contains C k T).card = 5
  change 2 * (∑ T ∈ B.filter dense, w T) + (∑ T ∈ B.filter heavy, w T) ≤ ∑ T ∈ D, w T at mass
  have hf : (∑ T ∈ A, w T * balance C k T) =
      ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
    dsimp [A]
    rw [sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases h : k ∈ T <;> simp [h]
  rw [← hf, ← sum_filter_add_sum_filter_not A (fun T => l ∈ T)]
  change 0 ≤ (∑ T ∈ B, w T * balance C k T) + ∑ T ∈ D, w T * balance C k T
  have no_loss : (∑ T ∈ D, w T) ≤ ∑ T ∈ D, w T * balance C k T := by
    apply sum_le_sum
    intro T hT
    obtain ⟨hA,hl⟩ := mem_filter.mp hT
    have h := asymmetric_no_prerequisite_counts C bot k l K (core k) pair T hl
    have h' : ((omits C k T).card : ℝ) + 1 ≤ (contains C k T).card := by exact_mod_cast h
    have hv : 1 ≤ balance C k T := by unfold balance; linarith
    simpa using mul_le_mul_of_nonneg_left hv (nn T (mem_filter.mp hA).1)
  have loss : ∀ T ∈ B,
      w T * (if dense T then (-2 : ℝ) else 0) + w T * (if heavy T then (-1 : ℝ) else 0) ≤
      w T * balance C k T := by
    intro T hT
    obtain ⟨hA,lt⟩ := mem_filter.mp hT
    obtain ⟨hW,kt⟩ := mem_filter.mp hA
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nn T hW)
    have three := asymmetric_five_counts C bot K core k l ne pair single out T (sz T hW) kt lt
    have three' : ((omits C k T).card : ℝ) ≤ (contains C k T).card + 3 := by exact_mod_cast three
    have htwo : ¬ heavy T → (omits C k T).card ≤ (contains C k T).card + 2 := by
      intro h
      by_contra bad
      have wst := asymmetric_five_worst C bot K core k l ne pair single out T (sz T hW) kt lt (by omega)
      exact h ⟨wst.2.2.2.1,wst.2.1⟩
    have hzero : ¬ dense T → (omits C k T).card ≤ (contains C k T).card := by
      intro h
      change ¬ 6 ≤ (omits C k T).card at h
      obtain ⟨rs,upper,lower⟩ :=
        asymmetric_five_count_bounds C bot K core k l ne pair single out T (sz T hW) kt lt
      let R := (((T.erase k).erase l).filter (fun i => K i ⊆ T)).image K
      change R.card ≤ 3 at rs
      change (omits C k T).card ≤ 2 ^ R.card at upper
      change R.card + 2 ≤ (contains C k T).card at lower
      interval_cases e : R.card <;> simp [e] at upper lower <;> omega
    by_cases hd : dense T
    · by_cases hh : heavy T
      · simp only [if_pos hd,if_pos hh,balance]
        linarith
      · have h' : ((omits C k T).card : ℝ) ≤ (contains C k T).card + 2 := by exact_mod_cast htwo hh
        simp only [if_pos hd,if_neg hh,balance]
        linarith
    · have h' : ((omits C k T).card : ℝ) ≤ (contains C k T).card := by exact_mod_cast hzero hd
      by_cases hh : heavy T <;> simp only [if_neg hd,hh,if_pos,if_false,balance,zero_add] <;> linarith
  have ss := sum_le_sum loss
  have hD : (∑ T ∈ B, w T * (if dense T then (-2 : ℝ) else 0)) =
      -2 * ∑ T ∈ B.filter dense, w T := by
    rw [mul_sum,sum_filter (s := B)]
    apply sum_congr rfl
    intro T _
    by_cases h : dense T <;> dsimp only [dense] at h ⊢ <;> simp [h,mul_comm]
  have hH : (∑ T ∈ B, w T * (if heavy T then (-1 : ℝ) else 0)) =
      -(∑ T ∈ B.filter heavy, w T) := by
    rw [← sum_neg_distrib,sum_filter (s := B)]
    apply sum_congr rfl
    intro T _
    by_cases h : heavy T <;> dsimp only [heavy] at h ⊢ <;> simp [h]
  rw [sum_add_distrib,hD,hH] at ss
  linarith

#print axioms asymmetric_five_weighted_refined
/-- The refined loss budget suffices for the exact conjectured nested
sums at degree n−5. -/
theorem phan_fifth_refined_core_budget [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        ∀ K : V → Finset V, (∀ i, IsCore (F.image compl) i (K i)) →
        K k = {k,l} → K l = {l} → (∀ i, i ≠ k → i ≠ l → k ∉ K i) →
        RefinedPairBudget (F.image compl) k l ((univ : Finset V).powersetCard 5)
          (fun T => ∏ i ∈ Tᶜ, x i)) :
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
  obtain ⟨k,hk⟩ := fifth_of_asymmetric_handler (F.image compl) bot closed
    ((univ : Finset V).powersetCard 5) (fun _ hT => (mem_powersetCard.mp hT).2.le)
    (fun T => ∏ i ∈ Tᶜ, x i) (fun _ _ => prod_nonneg fun i _ => nx i)
    (fun h => by
      obtain ⟨k,l,ne,hk,hl,budget⟩ := light h
      exact ⟨k,l,ne,hk,hl,fun K core pair single out =>
        asymmetric_five_weighted_refined (F.image compl) bot K core k l ne pair single out
          _ (fun _ hT => (mem_powersetCard.mp hT).2.le)
          (fun T => ∏ i ∈ Tᶜ, x i) (fun _ _ => prod_nonneg fun i _ => nx i) (budget K core pair single out)⟩)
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


/-- The refined loss budget suffices for the exact conjectured nested
sums at degree n−5. -/
theorem phan_fifth_refined_deficit [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        RefinedPairBudget (F.image compl) k l ((univ : Finset V).powersetCard 5)
          (fun T => ∏ i ∈ Tᶜ, x i)) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  apply phan_fifth_refined_core_budget F top cl m degree x nx
  intro h
  obtain ⟨k,l,ne,hk,hl,b⟩ := light h
  exact ⟨k,l,ne,hk,hl,fun _ _ _ _ _ => b⟩

#print axioms phan_fifth_refined_core_budget
#print axioms phan_fifth_refined_deficit
end UnionClosedBoundary
