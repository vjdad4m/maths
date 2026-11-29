import FifthProduct

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The members of a five-window on which exactly j chosen dependents
are present. -/
def dependentLayer (C : Finset (Finset V)) (T P : Finset V) (j : ℕ) : Finset (Finset V) :=
  C.filter (fun S => S ⊆ T ∧ (P ∩ S).card = j)

private theorem dependent_balance_layers (C : Finset (Finset V)) (T P : Finset V) :
    (∑ k ∈ P, balance C k T) =
      ∑ j ∈ range (P.card + 1),
        (dependentLayer C T P j).card * ((P.card : ℝ) - 2 * j) := by
  classical
  let A := C.filter (fun S => S ⊆ T)
  have term (k : V) :
      balance C k T = ∑ S ∈ A, if k ∈ S then (-1 : ℝ) else 1 := by
    unfold balance contains omits
    rw [Finset.sum_filter]
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    by_cases h : S ⊆ T <;> by_cases ks : k ∈ S <;> simp [h,ks]
  simp only [term]
  rw [sum_comm]
  have point (S : Finset V) :
      (∑ k ∈ P, if k ∈ S then (-1 : ℝ) else 1) = (P.card : ℝ) - 2 * (P ∩ S).card := by
    have hterm (k : V) : (if k ∈ S then (-1 : ℝ) else 1) =
        1 - 2 * (if k ∈ S then 1 else 0) := by
      by_cases h : k ∈ S <;> norm_num [h]
    simp only [hterm, sum_sub_distrib, ← mul_sum]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
  simp only [point]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := range (P.card+1)) (g := fun S : Finset V => (P ∩ S).card)
    (fun S (_ : S ∈ A) => mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left)))]
  apply sum_congr rfl
  intro j _
  have hA : A.filter (fun S : Finset V => (P ∩ S).card = j) = dependentLayer C T P j := by
    simp [A, dependentLayer, filter_filter, and_comm]
  rw [hA]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro S hs
  rw [(mem_filter.mp hs).2.2]

/-- Counting the occupied dependent subsets and available outside cores
bounds every nonzero layer. At layer zero the available cores, the
empty set and the root singleton are all distinct contributions. -/
theorem dependent_layer_bounds
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (T P : Finset V) (l : V) (lt : l ∈ T) (lp : l ∉ P) (pt : P ⊆ T)
    (single : K l = {l}) (dep : ∀ k ∈ P, K k = {k,l})
    (out : ∀ i, i ∉ P → i ≠ l → ∀ k ∈ P, k ∉ K i) :
    let R := (((T \ P).erase l).filter fun i => K i ⊆ T).image K
    R.card + P.card + 1 ≤ T.card ∧
      R.card + 2 ≤ (dependentLayer C T P 0).card ∧
      P.card ≤ (dependentLayer C T P 1).card ∧
      ∀ j, 0 < j → (dependentLayer C T P j).card ≤ P.card.choose j * 2^R.card := by
  classical
  let I := ((T \ P).erase l).filter fun i => K i ⊆ T
  let R := I.image K
  have outside (i : V) (hi : i ∈ I) : i ∉ P ∧ i ≠ l ∧ K i ⊆ T := by
    obtain ⟨he,sub⟩ := mem_filter.mp hi
    obtain ⟨il,isd⟩ := mem_erase.mp he
    exact ⟨(mem_sdiff.mp isd).2,il,sub⟩
  have rle : R.card + P.card + 1 ≤ T.card := by
    have a := card_sdiff_add_card_eq_card pt
    have b : ((T \ P).erase l).card = (T \ P).card - 1 :=
      card_erase_of_mem (mem_sdiff.mpr ⟨lt,lp⟩)
    have hpos : 0 < (T \ P).card := card_pos.mpr ⟨l,mem_sdiff.mpr ⟨lt,lp⟩⟩
    have c : R.card ≤ I.card := card_image_le
    have d : I.card ≤ ((T \ P).erase l).card := card_le_card (filter_subset _ _)
    omega
  have emptyinter (S : Finset V) (h : ∀ k ∈ P, k ∉ S) : (P ∩ S).card = 0 := by
    rw [card_eq_zero]
    exact eq_empty_iff_forall_not_mem.mpr fun k hk => h k (mem_inter.mp hk).1 (mem_inter.mp hk).2
  have rsub : R ⊆ dependentLayer C T P 0 := by
    intro A ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨ip,il,it⟩ := outside i hi
    exact mem_filter.mpr ⟨(core i).1,it,emptyinter _ (out i ip il)⟩
  have diff (A : Finset V) (ha : A ∈ R) : A ≠ ∅ ∧ A ≠ {l} := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hh := (core i).2.1
    exact ⟨fun eq => not_mem_empty _ (eq ▸ hh),
      fun eq => (outside i hi).2.1 (mem_singleton.mp (eq ▸ hh))⟩
  have z0 : (∅ : Finset V) ∈ dependentLayer C T P 0 := by simp [dependentLayer,bot]
  have zl : ({l} : Finset V) ∈ dependentLayer C T P 0 :=
    mem_filter.mpr ⟨single ▸ (core l).1,singleton_subset_iff.mpr lt,
      emptyinter _ (by intro k hk; exact fun h => lp ((mem_singleton.mp h) ▸ hk))⟩
  have lower0 : R.card + 2 ≤ (dependentLayer C T P 0).card := by
    have na : ({l} : Finset V) ∉ R := fun h => (diff _ h).2 rfl
    have nb : (∅ : Finset V) ∉ insert ({l} : Finset V) R := by
      simp only [mem_insert]
      exact fun h => h.elim (fun e => singleton_ne_empty l e.symm) (fun hR => (diff _ hR).1 rfl)
    have h := card_le_card (insert_subset_iff.mpr ⟨z0,insert_subset_iff.mpr ⟨zl,rsub⟩⟩)
    rwa [card_insert_of_not_mem nb,card_insert_of_not_mem na] at h
  have pEq (k : V) (hk : k ∈ P) : P ∩ ({k,l} : Finset V) = {k} := by
    ext x
    constructor
    · intro h
      obtain ⟨xp,xkl⟩ := mem_inter.mp h
      exact (mem_insert.mp xkl).elim (fun e => mem_singleton.mpr e)
        (fun e => (lp ((mem_singleton.mp e) ▸ xp)).elim)
    · intro hx
      have e := mem_singleton.mp hx
      exact mem_inter.mpr ⟨e.symm ▸ hk,mem_insert.mpr (Or.inl e)⟩
  have lower1 : P.card ≤ (dependentLayer C T P 1).card := by
    apply card_le_card_of_injOn (fun k => ({k,l} : Finset V))
    · intro k hk
      exact mem_filter.mpr ⟨dep k hk ▸ (core k).1,
        insert_subset_iff.mpr ⟨pt hk,singleton_subset_iff.mpr lt⟩,by simp [pEq k hk]⟩
    · intro a ha b hb e
      change ({a,l} : Finset V) = {b,l} at e
      have ef : ({a} : Finset V) = {b} := by rw [← pEq a ha,← pEq b hb,e]
      simpa using ef
  refine ⟨rle,lower0,lower1,?_⟩
  intro j hj
  rw [← card_powersetCard j P,← card_powerset,← card_product]
  let f := fun S : Finset V => (P ∩ S, R.filter fun A => A ⊆ S)
  have root (S : Finset V) (hs : S ∈ dependentLayer C T P j) : l ∈ S := by
    obtain ⟨hc,_,sz⟩ := mem_filter.mp hs
    have nz : 0 < (P ∩ S).card := sz ▸ hj
    obtain ⟨k,hk⟩ := card_pos.mp nz
    obtain ⟨kp,ks⟩ := mem_inter.mp hk
    have sub := (core k).2.2 _ hc ks
    rw [dep k kp] at sub
    exact sub (by simp)
  apply card_le_card_of_injOn f
  · intro S hs
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,(mem_filter.mp hs).2.2⟩,
      mem_powerset.mpr (filter_subset _ _)⟩
  · intro S hs U hu e
    have forward (A B : Finset V) (ha : A ∈ dependentLayer C T P j)
        (hb : B ∈ dependentLayer C T P j) (eq : f A = f B) : A ⊆ B := by
      intro i hi
      by_cases ip : i ∈ P
      · have h : i ∈ P ∩ A := mem_inter.mpr ⟨ip,hi⟩
        have hEq : P ∩ A = P ∩ B := congrArg Prod.fst eq
        exact (mem_inter.mp (hEq ▸ h)).2
      by_cases il : i = l
      · exact il.symm ▸ root B hb
      obtain ⟨hac,hat,_⟩ := mem_filter.mp ha
      have sub := (core i).2.2 _ hac hi
      have ii : i ∈ I := mem_filter.mpr
        ⟨mem_erase.mpr ⟨il,mem_sdiff.mpr ⟨hat hi,ip⟩⟩,sub.trans hat⟩
      have hfa : K i ∈ (f A).2 := mem_filter.mpr ⟨mem_image.mpr ⟨i,ii,rfl⟩,sub⟩
      have hfb : K i ∈ (f B).2 := eq ▸ hfa
      exact (mem_filter.mp hfb).2 (core i).2.1
    exact Subset.antisymm (forward S U hs hu e) (forward U S hu hs e.symm)

#print axioms dependent_layer_bounds

/-- When a five-window contains a root and at least two of its
dependents, the dependents have nonnegative combined balance. -/
theorem dependent_group_window_nonnegative
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (T P : Finset V) (l : V) (lt : l ∈ T) (lp : l ∉ P) (pt : P ⊆ T)
    (single : K l = {l}) (dep : ∀ k ∈ P, K k = {k,l})
    (out : ∀ i, i ∉ P → i ≠ l → ∀ k ∈ P, k ∉ K i)
    (sz : T.card ≤ 5) (many : 2 ≤ P.card) : 0 ≤ ∑ k ∈ P, balance C k T := by
  classical
  let R := (((T \ P).erase l).filter fun i => K i ⊆ T).image K
  let r := R.card
  let q := P.card
  obtain ⟨sizes,z,o,upp⟩ := dependent_layer_bounds C bot K core T P l lt lp pt single dep out
  change r + q + 1 ≤ T.card at sizes
  change r + 2 ≤ (dependentLayer C T P 0).card at z
  change q ≤ (dependentLayer C T P 1).card at o
  change ∀ j, 0 < j → (dependentLayer C T P j).card ≤ q.choose j * 2^r at upp
  have q2 : 2 ≤ q := many
  have q4 : q ≤ 4 := by omega
  have h0 : (r : ℝ) + 2 ≤ (dependentLayer C T P 0).card := by exact_mod_cast z
  have h1 : (q : ℝ) ≤ (dependentLayer C T P 1).card := by exact_mod_cast o
  have up (j : ℕ) (hj : 0 < j) :
    ((dependentLayer C T P j).card : ℝ) ≤ (q.choose j : ℝ) * (2 : ℝ)^r := by
    exact_mod_cast upp j hj
  have h₂ := up 2 (by decide)
  have h₃ := up 3 (by decide)
  have h₄ := up 4 (by decide)
  have nn (j : ℕ) : 0 ≤ ((dependentLayer C T P j).card : ℝ) := Nat.cast_nonneg _
  rw [dependent_balance_layers]
  change 0 ≤ ∑ j ∈ range (q + 1), (dependentLayer C T P j).card * ((q : ℝ) - 2 * j)
  interval_cases hq : q
  · have rle : r ≤ 2 := by omega
    interval_cases hr : r <;>
      norm_num [sum_range_succ,hq,hr] at h0 h₂ ⊢ <;> linarith
  · have rle : r ≤ 1 := by omega
    let n (j : ℕ) := (dependentLayer C T P j).card
    change r + 2 ≤ n 0 at z
    change 3 ≤ n 1 at o
    have c₂ := upp 2 (by decide)
    have c₃ := upp 3 (by decide)
    interval_cases hr : r <;> norm_num [hq,hr] at z c₂ c₃
    · have nat : 3 * n 3 + n 2 ≤ 3 * n 0 + n 1 := by
        change n 2 ≤ 3 at c₂
        change n 3 ≤ 1 at c₃
        omega
      have real : 3 * (n 3 : ℝ) + n 2 ≤ 3 * (n 0 : ℝ) + n 1 := by exact_mod_cast nat
      norm_num [sum_range_succ,hq]
      dsimp [n] at real
      linarith
    · have nat : 3 * n 3 + n 2 ≤ 3 * n 0 + n 1 := by
        change n 2 ≤ 6 at c₂
        change n 3 ≤ 2 at c₃
        omega
      have real : 3 * (n 3 : ℝ) + n 2 ≤ 3 * (n 0 : ℝ) + n 1 := by exact_mod_cast nat
      norm_num [sum_range_succ,hq]
      dsimp [n] at real
      linarith
  · have hr : r = 0 := by omega
    let n (j : ℕ) := (dependentLayer C T P j).card
    change r + 2 ≤ n 0 at z
    change 4 ≤ n 1 at o
    have c₃ := upp 3 (by decide)
    have c₄ := upp 4 (by decide)
    norm_num [hq,hr] at z c₃ c₄
    change n 3 ≤ 4 at c₃
    change n 4 ≤ 1 at c₄
    have nat : 4 * n 4 + 2 * n 3 ≤ 4 * n 0 + 2 * n 1 := by omega
    have real : 4 * (n 4 : ℝ) + 2 * n 3 ≤ 4 * (n 0 : ℝ) + 2 * n 1 := by exact_mod_cast nat
    norm_num [sum_range_succ,hq]
    dsimp [n] at real
    linarith

#print axioms dependent_group_window_nonnegative

/-- Averaging across all dependents of a root charges only windows
meeting the group exactly once. A root-free window earns at least one
unit for every dependent it contains. -/
theorem dependent_group_weighted
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (P : Finset V) (hn : P.Nonempty) (l : V) (lp : l ∉ P)
    (single : K l = {l}) (dep : ∀ k ∈ P, K k = {k,l})
    (out : ∀ i, i ∉ P → i ≠ l → ∀ k ∈ P, k ∉ K i)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : 3 * (∑ T ∈ W.filter (fun T => l ∈ T ∧ (P ∩ T).card = 1), w T)
      ≤ ∑ T ∈ W.filter (fun T => l ∉ T), w T * (P ∩ T).card) :
    ∃ k ∈ P, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  classical
  have outside (T : Finset V) (i : V) (hi : i ∉ P ∩ T) (il : i ≠ l)
      (k : V) (hk : k ∈ P ∩ T) : k ∉ K i := by
    by_cases ip : i ∈ P
    · rw [dep i ip]
      have ki : k ≠ i := fun eq => hi (eq ▸ hk)
      have kl : k ≠ l := fun eq => lp (eq ▸ (mem_inter.mp hk).1)
      simp [ki,kl]
    · exact out i ip il k (mem_inter.mp hk).1
  have localBound (T : Finset V) (ht : T ∈ W) :
      (if l ∈ T then if (P ∩ T).card = 1 then (-3 : ℝ) else 0 else (P ∩ T).card)
        ≤ ∑ k ∈ P ∩ T, balance C k T := by
    by_cases lt : l ∈ T
    · simp only [if_pos lt]
      by_cases zero : (P ∩ T).card = 0
      · simp [card_eq_zero.mp zero]
      by_cases one : (P ∩ T).card = 1
      · obtain ⟨k,he⟩ := card_eq_one.mp one
        have hi : k ∈ P ∩ T := he.symm ▸ mem_singleton_self k
        have kp := (mem_inter.mp hi).1
        have kt := (mem_inter.mp hi).2
        have ne : k ≠ l := fun eq => lp (eq ▸ kp)
        have o (i : V) (ik : i ≠ k) (il : i ≠ l) : k ∉ K i :=
          outside T i (by simpa [he] using ik) il k hi
        have h := asymmetric_five_counts C bot K core k l ne (dep k kp) single o T (sz T ht) kt lt
        have h' : ((omits C k T).card : ℝ) ≤ (contains C k T).card + 3 := by exact_mod_cast h
        simp only [if_pos one,he,card_singleton,if_true,sum_singleton,balance]
        linarith
      · simp only [if_neg one]
        exact dependent_group_window_nonnegative C bot K core T (P ∩ T) l lt
          (fun h => lp (mem_inter.mp h).1) inter_subset_right single
          (fun k hk => dep k (mem_inter.mp hk).1) (outside T) (sz T ht) (by omega)
    · simp only [if_neg lt]
      have lhs : ((P ∩ T).card : ℝ) = ∑ _ ∈ P ∩ T, (1 : ℝ) := by simp
      rw [lhs]
      apply sum_le_sum
      intro k hk
      have kp := (mem_inter.mp hk).1
      have ne : k ≠ l := fun eq => lp (eq ▸ kp)
      have h := asymmetric_no_prerequisite_counts C bot k l K (core k) (dep k kp) T lt
      have h' : ((omits C k T).card : ℝ) + 1 ≤ (contains C k T).card := by exact_mod_cast h
      unfold balance
      linarith
  have total := sum_le_sum (fun T ht => mul_le_mul_of_nonneg_left (localBound T ht) (nn T ht))
  have point (T : Finset V) :
      w T * (if l ∈ T then if (P ∩ T).card = 1 then (-3 : ℝ) else 0 else (P ∩ T).card) =
      (if l ∉ T then w T * (P ∩ T).card else 0) +
        (if l ∈ T ∧ (P ∩ T).card = 1 then w T * (-3) else 0) := by
    by_cases lt : l ∈ T <;> by_cases one : (P ∩ T).card = 1 <;> simp [lt,one]
  simp only [point,sum_add_distrib,← sum_filter,← sum_mul] at total
  have good : 0 ≤ ∑ T ∈ W, w T * ∑ k ∈ P ∩ T, balance C k T := by
    rw [mul_neg, mul_comm _ (3 : ℝ)] at total
    linarith
  by_cases hgood : ∃ k ∈ P, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0)
  · exact hgood
  exfalso
  have neg : (∑ k ∈ P, ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0)) < 0 :=
    sum_neg (fun k hk => lt_of_not_ge (fun h => hgood ⟨k,hk,h⟩)) hn
  rw [sum_comm] at neg
  have eq (T : Finset V) : (∑ k ∈ P, w T * (if k ∈ T then balance C k T else 0)) =
      w T * ∑ k ∈ P ∩ T, balance C k T := by rw [← mul_sum,← sum_filter,filter_mem_eq_inter]
  simp only [eq] at neg
  exact (not_lt_of_ge good) neg

#print axioms dependent_group_weighted

/-- Transport the dependent-group test to Phan’s original nested sums. -/
theorem phan_fifth_group_budget [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (K : V → Finset V) (core : ∀ i, IsCore (F.image compl) i (K i))
    (P : Finset V) (hn : P.Nonempty) (l : V) (lp : l ∉ P)
    (single : K l = {l}) (dep : ∀ k ∈ P, K k = {k,l})
    (out : ∀ i, i ∉ P → i ≠ l → ∀ k ∈ P, k ∉ K i)
    (mass : let W := (univ : Finset V).powersetCard 5
      3 * (∑ T ∈ W.filter (fun T => l ∈ T ∧ (P ∩ T).card = 1), ∏ i ∈ Tᶜ, x i)
        ≤ ∑ T ∈ W.filter (fun T => l ∉ T), (∏ i ∈ Tᶜ, x i) * (P ∩ T).card) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  apply phan_of_coefficients F m x
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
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
  obtain ⟨k,_,hk⟩ := dependent_group_weighted (F.image compl) bot K core P hn l lp
    single dep out ((univ : Finset V).powersetCard 5) (fun _ hT => (mem_powersetCard.mp hT).2.le)
    (fun T => ∏ i ∈ Tᶜ, x i) (fun _ _ => prod_nonneg fun i _ => nx i) mass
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

#print axioms phan_fifth_group_budget
end UnionClosedBoundary
