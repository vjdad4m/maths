import FifthDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- The number of distinct available outside cores controls both sides
of the five-window count. -/
theorem asymmetric_five_count_bounds
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (T : Finset V) (sz : T.card ≤ 5) (kt : k ∈ T) (lt : l ∈ T) :
    let I := ((T.erase k).erase l).filter fun i => K i ⊆ T
    let R := I.image K
    R.card ≤ 3 ∧ (omits C k T).card ≤ 2 ^ R.card ∧ R.card + 2 ≤ (contains C k T).card := by
  classical
  let I := ((T.erase k).erase l).filter fun i => K i ⊆ T
  let R := I.image K
  have outside {i : V} (hi : i ∈ I) : i ≠ k ∧ i ≠ l ∧ K i ⊆ T := by
    have h := mem_filter.mp hi
    exact ⟨(mem_erase.mp (mem_erase.mp h.1).2).1, (mem_erase.mp h.1).1, h.2⟩
  have rle : R.card ≤ 3 := by
    have lt' : l ∈ T.erase k := mem_erase.mpr ⟨ne.symm,lt⟩
    have h₁ := card_erase_of_mem kt
    have h₂ := card_erase_of_mem lt'
    have h₃ : I.card ≤ ((T.erase k).erase l).card := card_le_card (filter_subset _ _)
    have h₄ : R.card ≤ I.card := card_image_le
    omega
  have rk (S : Finset V) (hs : S ∈ omits C k T) : k ∈ S ∧ l ∈ S := by
    obtain ⟨hc,_,hit⟩ := mem_filter.mp hs
    have h := (core k).2.2 _ hc hit
    rw [pair] at h
    exact ⟨hit,h (by simp)⟩
  let f := fun S : Finset V => R.filter fun A => A ⊆ S
  have upper : (omits C k T).card ≤ 2 ^ R.card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn f
    · intro S _
      exact mem_powerset.mpr (filter_subset _ _)
    · intro S hs U hu e
      have forward (A B : Finset V) (ha : A ∈ omits C k T)
          (hb : B ∈ omits C k T) (eq : f A = f B) : A ⊆ B := by
        intro i hi
        by_cases ik : i = k
        · exact ik.symm ▸ (rk B hb).1
        by_cases il : i = l
        · exact il.symm ▸ (rk B hb).2
        obtain ⟨hac,hat,_⟩ := mem_filter.mp ha
        have sub := (core i).2.2 _ hac hi
        have ii : i ∈ I := mem_filter.mpr ⟨mem_erase.mpr
          ⟨il,mem_erase.mpr ⟨ik,hat hi⟩⟩,sub.trans hat⟩
        have hfa : K i ∈ f A := mem_filter.mpr ⟨mem_image.mpr ⟨i,ii,rfl⟩,sub⟩
        have hbmem : K i ∈ f B := eq ▸ hfa
        have hbsub : K i ⊆ B := (mem_filter.mp hbmem).2
        exact hbsub (core i).2.1
      exact Subset.antisymm (forward S U hs hu e) (forward U S hu hs e.symm)
  have rsub : R ⊆ contains C k T := by
    intro A ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨ik,il,hsub⟩ := outside hi
    exact mem_filter.mpr ⟨(core i).1,hsub,out i ik il⟩
  have diff (A : Finset V) (ha : A ∈ R) : A ≠ ∅ ∧ A ≠ {l} := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hh := (core i).2.1
    exact ⟨fun eq => not_mem_empty _ (eq ▸ hh),
      fun eq => (outside hi).2.1 (mem_singleton.mp (eq ▸ hh))⟩
  have sl : ({l} : Finset V) ∈ contains C k T :=
    mem_filter.mpr ⟨single ▸ (core l).1, singleton_subset_iff.mpr lt, by simpa using ne⟩
  have ze : (∅ : Finset V) ∈ contains C k T :=
    mem_filter.mpr ⟨bot,empty_subset _,not_mem_empty _⟩
  have notsl : ({l} : Finset V) ∉ R := fun h => (diff _ h).2 rfl
  have notze : (∅ : Finset V) ∉ insert ({l} : Finset V) R := by
    simp only [mem_insert]
    exact fun h => h.elim (fun e => singleton_ne_empty l e.symm) (fun hR => (diff _ hR).1 rfl)
  have lower : R.card + 2 ≤ (contains C k T).card := by
    have sub := insert_subset_iff.mpr ⟨ze,insert_subset_iff.mpr ⟨sl,rsub⟩⟩
    have h := card_le_card sub
    rw [card_insert_of_not_mem notze,card_insert_of_not_mem notsl] at h
    omega
  exact ⟨rle,upper,lower⟩

/-- A five-window containing both members of an asymmetric pair
has deficit at most three. -/
theorem asymmetric_five_counts
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (T : Finset V) (sz : T.card ≤ 5) (kt : k ∈ T) (lt : l ∈ T) :
    (omits C k T).card ≤ (contains C k T).card + 3 := by
  obtain ⟨rle, upper, lower⟩ :=
    asymmetric_five_count_bounds C bot K core k l ne pair single out T sz kt lt
  let R := (((T.erase k).erase l).filter (fun i => K i ⊆ T)).image K
  change R.card ≤ 3 at rle
  change (omits C k T).card ≤ 2 ^ R.card at upper
  change R.card + 2 ≤ (contains C k T).card at lower
  have pow_le : 2 ^ R.card ≤ R.card + 5 := by
    interval_cases h : R.card <;> decide
  omega

theorem asymmetric_no_prerequisite_counts
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (k l : V) (K : V → Finset V) (core : IsCore C k (K k))
    (pair : K k = {k,l}) (T : Finset V) (lt : l ∉ T) :
    (omits C k T).card + 1 ≤ (contains C k T).card := by
  have hzero : omits C k T = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro S hs
    obtain ⟨hc,sub,hk⟩ := mem_filter.mp hs
    have h := core.2.2 _ hc hk
    rw [pair] at h
    exact lt (sub (h (by simp)))
  have hz : (∅ : Finset V) ∈ contains C k T :=
    mem_filter.mpr ⟨bot,empty_subset _,not_mem_empty _⟩
  rw [hzero,card_empty,zero_add]
  exact card_pos.mpr ⟨_,hz⟩

#print axioms asymmetric_five_count_bounds
#print axioms asymmetric_five_counts
#print axioms asymmetric_no_prerequisite_counts
/-- A positive contribution from windows without the prerequisite pays
for the possible deficit in windows with it. The hypothesis refers to the
actual total weight of the two classes, not their number of members. -/
theorem asymmetric_five_weighted
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : 3 * (∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T), w T)
      ≤ ∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), w T) :
    0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  classical
  let A := W.filter (fun T => k ∈ T)
  have hA : (∑ T ∈ A, w T * balance C k T) =
      ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
    rw [show A = W.filter (fun T => k ∈ T) from rfl, sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases h : k ∈ T <;> simp [h]
  rw [← hA, ← sum_filter_add_sum_filter_not A (fun T => l ∈ T)]
  have lo₁ : (∑ T ∈ A.filter (fun T => l ∈ T), w T * (-3)) ≤
      ∑ T ∈ A.filter (fun T => l ∈ T), w T * balance C k T := by
    apply sum_le_sum
    intro T hT
    obtain ⟨hAT,lt⟩ := mem_filter.mp hT
    obtain ⟨hWT,kt⟩ := mem_filter.mp hAT
    apply mul_le_mul_of_nonneg_left _ (nn T hWT)
    have h := asymmetric_five_counts C bot K core k l ne pair single out T (sz T hWT) kt lt
    have h' : ((omits C k T).card : ℝ) ≤ (contains C k T).card + 3 := by exact_mod_cast h
    unfold balance
    linarith
  have lo₂ : (∑ T ∈ A.filter (fun T => l ∉ T), w T) ≤
      ∑ T ∈ A.filter (fun T => l ∉ T), w T * balance C k T := by
    apply sum_le_sum
    intro T hT
    obtain ⟨hAT,lt⟩ := mem_filter.mp hT
    obtain ⟨hWT,_⟩ := mem_filter.mp hAT
    have h := asymmetric_no_prerequisite_counts C bot k l K (core k) pair T lt
    have h' : ((omits C k T).card : ℝ) + 1 ≤ (contains C k T).card := by exact_mod_cast h
    have hv : 1 ≤ balance C k T := by unfold balance; linarith
    simpa using mul_le_mul_of_nonneg_left hv (nn T hWT)
  rw [← sum_mul] at lo₁
  change 3 * (∑ T ∈ A.filter (fun T => l ∈ T), w T) ≤
    ∑ T ∈ A.filter (fun T => l ∉ T), w T at mass
  linarith

#print axioms asymmetric_five_weighted

/-- The exact structural alternative: either the previous pointwise or
symmetric arguments apply, or a genuine prerequisite pair remains. -/
theorem fifth_of_asymmetric_handler [Fintype V] [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (select : (∃ k l : V, k ≠ l ∧ IsCore C k {k,l} ∧ IsCore C l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore C k {k,l} ∧ IsCore C l {l} ∧
      ∀ K : V → Finset V, (∀ i, IsCore C i (K i)) →
        K k = {k,l} → K l = {l} → (∀ i, i ≠ k → i ≠ l → k ∉ K i) →
        0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0)) :
    ∃ k : V, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  classical
  have point (k : V) (good : ∀ T ∈ W, (omits C k T).card ≤ (contains C k T).card) :
      0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
    apply sum_nonneg
    intro T hT
    apply mul_nonneg (nn T hT)
    split
    · apply sub_nonneg.mpr
      exact_mod_cast good T hT
    · exact le_rfl
  by_cases occ : ∀ k : V, ∃ S ∈ C, k ∈ S
  · choose K core using fun k => core_exists cl k (occ k)
    obtain ⟨a,_,maxK⟩ := (univ : Finset V).exists_max_image (fun k => (K k).card) univ_nonempty
    by_cases large : 4 ≤ (K a).card
    · exact ⟨a,point a (fun T hT => fifth_of_large_core C bot K core a
        (fun j => maxK j (mem_univ _)) large T (sz T hT))⟩
    have up (j : V) : (K j).card ≤ 3 := by
      have b := maxK j (mem_univ j)
      omega
    by_cases branch : ∃ i j : V, (K i).card = 3 ∧ j ∈ K i ∧ K j ≠ K i
    · obtain ⟨i,j,hi,hji,hne⟩ := branch
      exact ⟨i,point i (fun T hT => fifth_of_asymmetric_max_core C bot K core i
        (fun u => (up u).trans hi.ge) hi.ge j hji hne T (sz T hT))⟩
    by_cases sym : ∀ i j : V, j ∈ K i → K j = K i
    · exact fifth_of_symmetric_cores C bot cl K core sym W sz w nn
    obtain ⟨k,ns⟩ := not_forall.mp sym
    obtain ⟨l,hs⟩ := not_forall.mp ns
    have kl := _root_.not_imp.mp hs
    have ne : k ≠ l := fun h => kl.2 (by rw [h])
    have sub : K l ⊆ K k := (core l).2.2 _ (core k).1 kl.1
    have lt : (K l).card < (K k).card := by
      apply lt_of_le_of_ne (card_le_card sub)
      intro e
      exact kl.2 (eq_of_subset_of_card_le sub e.ge)
    have hk3 : (K k).card ≠ 3 := fun eq => branch ⟨k,l,eq,kl⟩
    have hlpos := card_pos.mpr (show (K l).Nonempty from ⟨l,(core l).2.1⟩)
    have two : (K k).card = 2 := by have h := up k; omega
    have one : (K l).card = 1 := by omega
    have pair : K k = {k,l} := by
      symm
      apply eq_of_subset_of_card_le
      · intro j hj
        rcases mem_insert.mp hj with e|e
        · exact e.symm ▸ (core k).2.1
        · exact (mem_singleton.mp e).symm ▸ kl.1
      · simpa [ne] using two.le
    have single : K l = {l} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (core l).2.1)
        (by simpa using one.le)).symm
    have coreEq (v : V) (S : Finset V) (hS : IsCore C v S) : K v = S :=
      Subset.antisymm ((core v).2.2 _ hS.1 hS.2.1) (hS.2.2 _ (core v).1 (core v).2.1)
    obtain ⟨k',l',ne',hk',hl',good⟩ := select ⟨k,l,ne,pair ▸ core k,single ▸ core l⟩
    clear pair single
    have pair' := coreEq k' {k',l'} hk'
    have single' := coreEq l' {l'} hl'
    have two' : (K k').card = 2 := by rw [pair',card_pair ne']
    have out (i : V) (ik : i ≠ k') (il : i ≠ l') : k' ∉ K i := by
      intro h
      have inc := (core k').2.2 _ (core i).1 h
      have ni : i ∉ K k' := by simp [pair',ik,il]
      have inc' : insert i (K k') ⊆ K i :=
        insert_subset_iff.mpr ⟨(core i).2.1,inc⟩
      have bound := card_le_card inc'
      rw [card_insert_of_not_mem ni,two'] at bound
      have three : (K i).card = 3 := by have h := up i; omega
      exact branch ⟨i,k',three,h,fun e => ni (e.symm ▸ (core i).2.1)⟩
    exact ⟨k',good K core pair' single' out⟩
  · obtain ⟨k,nk⟩ := not_forall.mp occ
    refine ⟨k,point k fun T _ => ?_⟩
    have eq : omits C k T = ∅ := eq_empty_iff_forall_not_mem.mpr fun S hS =>
      nk ⟨S,(mem_filter.mp hS).1,(mem_filter.mp hS).2.2⟩
    simp [eq]

/-- A three-to-one mass test handles a chosen asymmetric pair. -/
theorem fifth_of_some_asymmetric_pair_mass [Fintype V] [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : (∃ k l : V, k ≠ l ∧ IsCore C k {k,l} ∧ IsCore C l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore C k {k,l} ∧ IsCore C l {l} ∧
      3 * (∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T), w T)
      ≤ ∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), w T) :
    ∃ k : V, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  apply fifth_of_asymmetric_handler C bot cl W sz w nn
  intro h
  obtain ⟨k,l,ne,hk,hl,hm⟩ := mass h
  exact ⟨k,l,ne,hk,hl,fun K core pair single out =>
    asymmetric_five_weighted C bot K core k l ne pair single out W sz w nn hm⟩

#print axioms fifth_of_asymmetric_handler
#print axioms fifth_of_some_asymmetric_pair_mass

theorem fifth_of_asymmetric_pair_mass [Fintype V] [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : ∀ k l : V, k ≠ l → IsCore C k {k,l} → IsCore C l {l} →
      3 * (∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T), w T)
      ≤ ∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), w T) :
    ∃ k : V, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  apply fifth_of_some_asymmetric_pair_mass C bot cl W sz w nn
  rintro ⟨k,l,ne,hk,hl⟩
  exact ⟨k,l,ne,hk,hl,mass k l ne hk hl⟩

#print axioms fifth_of_asymmetric_pair_mass

theorem fifth_of_pair_mass [Fintype V] [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C)
    (W : Finset (Finset V)) (sz : ∀ T ∈ W, T.card ≤ 5)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : ∀ k l : V, k ≠ l →
      3 * (∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T), w T)
      ≤ ∑ T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), w T) :
    ∃ k : V, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) :=
  fifth_of_asymmetric_pair_mass C bot cl W sz w nn (fun k l ne _ _ => mass k l ne)

#print axioms fifth_of_pair_mass

theorem window_not_mem (U : Finset V) (l : V) (r : ℕ) :
    (U.powersetCard r).filter (fun T => l ∉ T) = (U.erase l).powersetCard r := by
  ext T
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,hc⟩,hn⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨fun e => hn (e ▸ hx),sub hx⟩,hc⟩
  · rintro ⟨sub,hc⟩
    exact ⟨⟨sub.trans (erase_subset _ _),hc⟩,fun h => not_mem_erase _ _ (sub h)⟩

theorem window_mem (U : Finset V) (k : V) (hk : k ∈ U) (r : ℕ) :
    (U.powersetCard (r+1)).filter (fun T => k ∈ T) =
      ((U.erase k).powersetCard r).image (insert k) := by
  ext T
  simp only [mem_filter,mem_powersetCard,mem_image]
  constructor
  · rintro ⟨⟨sub,hc⟩,hit⟩
    have sub' : T.erase k ⊆ U.erase k :=
      fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,sub (mem_erase.mp hx).2⟩
    exact ⟨T.erase k,⟨sub',by rw [card_erase_of_mem hit,hc]; omega⟩,insert_erase hit⟩
  · rintro ⟨A,⟨sub,hc⟩,rfl⟩
    have na : k ∉ A := fun h => not_mem_erase _ _ (sub h)
    exact ⟨⟨insert_subset_iff.mpr ⟨hk,sub.trans (erase_subset _ _)⟩,
      by rw [card_insert_of_not_mem na,hc]⟩,mem_insert_self _ _⟩

private theorem card_insert_image (A : Finset (Finset V)) (k : V)
    (no : ∀ T ∈ A, k ∉ T) : (A.image (insert k)).card = A.card := by
  apply card_image_of_injOn
  intro S hs T ht e
  have er (U : Finset V) (hu : k ∉ U) : (insert k U).erase k = U :=
    erase_insert hu
  simpa only [er S (no S hs),er T (no T ht)] using congrArg (erase · k) e

private theorem uniform_five_mass [Fintype V] (large : 17 ≤ Fintype.card V)
    (c : ℝ) (nn : 0 ≤ c) (k l : V) (ne : k ≠ l) :
    let W := (univ : Finset V).powersetCard 5
    3 * (∑ _T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∈ T), c)
      ≤ ∑ _T ∈ (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T), c := by
  classical
  let U := (univ : Finset V).erase k
  let B := U.erase l
  have lu : l ∈ U := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have cardB : B.card = Fintype.card V - 2 := by
    simp only [B,U,card_erase_of_mem lu,card_erase_of_mem (mem_univ k),card_univ]
    omega
  have noU (T : Finset V) (hT : T ∈ U.powersetCard 4) : k ∉ T :=
    fun h => not_mem_erase _ _ ((mem_powersetCard.mp hT).1 h)
  have hinit : ((univ : Finset V).powersetCard 5).filter (fun T => k ∈ T) =
      (U.powersetCard 4).image (insert k) := window_mem _ _ (mem_univ k) 4
  have hpos : (((U.powersetCard 4).image (insert k)).filter (fun T => l ∈ T)).card =
      B.card.choose 3 := by
    rw [filter_image]
    simp only [Function.comp_apply,mem_insert,ne.symm,false_or]
    rw [card_insert_image _ _ (fun T hT => noU T (mem_filter.mp hT).1)]
    rw [window_mem U l lu 3,card_insert_image]
    · exact card_powersetCard 3 B
    · intro T hT ht
      exact not_mem_erase _ _ ((mem_powersetCard.mp hT).1 ht)
  have hneg : (((U.powersetCard 4).image (insert k)).filter (fun T => l ∉ T)).card =
      B.card.choose 4 := by
    rw [filter_image]
    simp only [Function.comp_apply,mem_insert,ne.symm,false_or]
    rw [card_insert_image _ _ (fun T hT => noU T (mem_filter.mp hT).1)]
    rw [window_not_mem]
    exact card_powersetCard 4 B
  have hge : 12 ≤ B.card - 3 := by omega
  have hchoose : 3 * B.card.choose 3 ≤ B.card.choose 4 := by
    have e : B.card.choose 4 * 4 = B.card.choose 3 * (B.card - 3) :=
      Nat.choose_succ_right_eq _ 3
    have h := Nat.mul_le_mul_left (B.card.choose 3) hge
    omega
  have hr : 3 * (B.card.choose 3 : ℝ) ≤ (B.card.choose 4 : ℝ) := by exact_mod_cast hchoose
  dsimp only
  rw [hinit]
  simp only [sum_const,nsmul_eq_mul,hpos,hneg]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr nn

/-- Uniformly weighted five-element windows satisfy the conjectured
balance on every ground set of size at least 17. -/
theorem fifth_uniform_windows [Fintype V] [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C)
    (large : 17 ≤ Fintype.card V) (c : ℝ) (nn : 0 ≤ c) :
    ∃ k : V, 0 ≤ ∑ T ∈ (univ : Finset V).powersetCard 5,
      c * (if k ∈ T then balance C k T else 0) :=
  fifth_of_pair_mass C bot cl _ (fun _ hT => (mem_powersetCard.mp hT).2.le)
    (fun _ => c) (fun _ _ => nn) (uniform_five_mass large c nn)

#print axioms fifth_uniform_windows

/-- Phan's original equal-weight inequality in degree n−5 for n≥17. -/
theorem phan_fifth_uniform [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : 17 ≤ Fintype.card V) (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : ℝ) (nn : 0 ≤ x) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ _i ∈ B, x) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ _i ∈ B, x := by
  classical
  apply phan_of_coefficients F m (fun _ => x)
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
  obtain ⟨k,hk⟩ := fifth_uniform_windows (F.image compl) bot closed large (x^m) (pow_nonneg nn _)
  rw [← eq,Finset.sum_image (fun _ _ _ _ e => compl_injective e)] at hk
  refine ⟨k,sub_nonneg.mp ?_⟩
  rw [← sum_sub_distrib]
  convert hk using 1
  apply sum_congr rfl
  intro B hB
  rw [← mul_sub]
  simp only [prod_const, (mem_powersetCard.mp hB).2]
  by_cases b : k ∈ B
  · have a0 : absent F k B = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
      (mem_filter.mp ha).2.2 ((mem_filter.mp ha).2.1 b)
    have p0 : present F k B = ∅ := eq_empty_iff_forall_not_mem.mpr fun A ha =>
      (mem_filter.mp ha).2.2.2 b
    simp [a0,p0,b]
  · simp [b,balance,count_present F k B b,count_absent]

#print axioms phan_fifth_uniform
end UnionClosedBoundary
