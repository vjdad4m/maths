import FifthSmallGroup
import FifthDeficit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Among the size-`r` subsets of a pool, count those containing
a given forced set. Removing the forced set leaves an arbitrary remainder. -/
theorem forced_windows_card (U P : Finset V) (sub : P ⊆ U) (r : ℕ)
    (pr : P.card ≤ r) :
    ((U.powersetCard r).filter (fun T => P ⊆ T)).card =
      (U.card - P.card).choose (r - P.card) := by
  classical
  let A := (U \ P).powersetCard (r - P.card)
  have none (B : Finset V) (hb : B ∈ A) : Disjoint B P := by
    apply disjoint_left.mpr
    intro i ib ip
    exact (mem_sdiff.mp ((mem_powersetCard.mp hb).1 ib)).2 ip
  have erase {B : Finset V} (hb : B ∈ A) : (P ∪ B) \ P = B := by
    ext i
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨h,hp⟩
      exact h.resolve_left hp
    · intro h
      exact ⟨Or.inr h,fun hp => disjoint_left.mp (none B hb) h hp⟩
  have inj : Set.InjOn (fun B => P ∪ B) ↑A := by
    intro B hb L hl e
    exact (erase hb).symm.trans ((congrArg (fun X : Finset V => X \ P) e).trans (erase hl))
  have eq : A.image (fun B => P ∪ B) = (U.powersetCard r).filter (fun T => P ⊆ T) := by
    ext T
    constructor
    · intro ht
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
      have ⟨inPool,sz⟩ := mem_powersetCard.mp hb
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨union_subset sub (fun _ hi => (mem_sdiff.mp (inPool hi)).1),?_⟩,
        subset_union_left⟩
      rw [card_union_of_disjoint (none B hb).symm,sz]
      omega
    · intro ht
      have ⟨hU,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
      have hP : P ⊆ T := (mem_filter.mp ht).2
      refine mem_image.mpr ⟨T \ P,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
      · intro i hi
        exact mem_sdiff.mpr ⟨hU (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
      · have e := card_sdiff_add_card_eq_card hP
        omega
      · ext i
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (hp|⟨hi,_⟩)
          · exact hP hp
          · exact hi
        · intro hi
          by_cases hp : i ∈ P
          · exact Or.inl hp
          · exact Or.inr ⟨hi,hp⟩
  rw [← eq,card_image_of_injOn inj,show A = (U \ P).powersetCard (r - P.card) from rfl,
    card_powersetCard]
  congr 1
  have e := card_sdiff_add_card_eq_card sub
  omega

#print axioms forced_windows_card

variable [Fintype V]

/-- The sum of root-free balances has one credit for each such window
and one credit for each occurrence of a singleton outsider. -/
theorem root_free_uniform_gain
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (k l : V) (hkl : k ≠ l) (pair : K k = {k,l})
    (Q : Finset V) (kq : k ∉ Q) (lq : l ∉ Q)
    (sq : ∀ i ∈ Q, K i = {i}) :
    let n := Fintype.card V
    let D := (((univ : Finset V).powersetCard 5).filter (fun T => k ∈ T)).filter (fun T => l ∉ T)
    ((n - 2).choose 4 : ℝ) + (Q.card : ℝ) * (n - 3).choose 3 ≤
      ∑ T ∈ D, balance C k T := by
  classical
  let U := (univ : Finset V).erase l
  let D := (((univ : Finset V).powersetCard 5).filter (fun T => k ∈ T)).filter (fun T => l ∉ T)
  let n := Fintype.card V
  have cd (i : V) (iq : i ∈ Q) :
      (D.filter (fun T => i ∈ T)).card = (n - 3).choose 3 := by
    have ik : i ≠ k := fun e => kq (e ▸ iq)
    have il : i ≠ l := fun e => lq (e ▸ iq)
    have ku : k ∈ U := mem_erase.mpr ⟨hkl,mem_univ _⟩
    have iu : i ∈ U := mem_erase.mpr ⟨il,mem_univ _⟩
    have eq : D.filter (fun T => i ∈ T) =
        (U.powersetCard 5).filter (fun T => ({i,k} : Finset V) ⊆ T) := by
      rw [← window_not_mem]
      ext T
      simp [D, insert_subset_iff, and_left_comm, and_comm, and_assoc]
    rw [eq,forced_windows_card _ _ (insert_subset_iff.mpr ⟨iu,singleton_subset_iff.mpr ku⟩) 5
      (by simp [card_pair ik]),card_pair ik]
    have cu : U.card = n - 1 := by simp [U,n,card_erase_of_mem (mem_univ l)]
    rw [cu,Nat.sub_sub]
  have cd0 : D.card = (n - 2).choose 4 := by
    have ku : k ∈ U := mem_erase.mpr ⟨hkl,mem_univ _⟩
    have eq : D = (U.powersetCard 5).filter (fun T => ({k} : Finset V) ⊆ T) := by
      rw [← window_not_mem]
      ext T
      simp [D,and_assoc,and_comm,and_left_comm]
    rw [eq,forced_windows_card _ _ (singleton_subset_iff.mpr ku) 5 (by simp),card_singleton]
    have cu : U.card = n - 1 := by simp [U,n,card_erase_of_mem (mem_univ l)]
    rw [cu,Nat.sub_sub]
  have cnt (T : Finset V) : ((Q ∩ T).card : ℝ) = ∑ i ∈ Q, if i ∈ T then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  have eval : (∑ T ∈ D, ((Q ∩ T).card : ℝ)) = (Q.card : ℝ) * (n - 3).choose 3 := by
    simp only [cnt]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ Q, ((n - 3).choose 3 : ℝ) := by
        apply sum_congr rfl
        intro i iq
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,cd i iq]
      _ = _ := by simp
  have localGain (T : Finset V) (ht : T ∈ D) : (1 : ℝ) + (Q ∩ T).card ≤ balance C k T := by
    have g := asymmetric_singleton_gain C bot K core k l pair Q kq sq T (mem_filter.mp ht).2
    have cast : ((omits C k T).card : ℝ) + (1 + (Q ∩ T).card) ≤ (contains C k T).card := by
      exact_mod_cast g
    unfold balance
    linarith
  have total := sum_le_sum localGain
  rw [sum_add_distrib,eval,sum_const,nsmul_eq_mul,mul_one,cd0] at total
  exact total

#print axioms root_free_uniform_gain

open scoped Classical in
/-- For a small nonnegative uniform instance, the combinatorial budget is
sufficient once the two classes of problematic windows are classified. -/
theorem small_group_window_balance
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (lo : 8 ≤ Fintype.card V) (hi : Fintype.card V ≤ 16)
    (Q S F : Finset V) (root : V → V)
    (kq : k ∉ Q) (lq : l ∉ Q) (sq : ∀ i ∈ Q, K i = {i})
    (qs : Q.card ≤ Fintype.card V - 2)
    (sc : S.card ≤ min (Q.card + 1) (Fintype.card V - 2))
    (fc : F.card ≤ min (2 * Q.card) (Fintype.card V - 2 - Q.card))
    (foreign : ∀ a ∈ F, a ≠ k ∧ a ≠ l ∧ root a ≠ k ∧ root a ≠ l ∧ a ≠ root a)
    (denseCase : ∀ T : Finset V, k ∈ T → l ∈ T → T.card = 5 →
      (∀ i ∈ (T.erase k).erase l, K i ⊆ T) →
      Set.InjOn K (↑((T.erase k).erase l) : Set V) →
      (T.erase k).erase l ⊆ S ∨ ∃ a ∈ F, a ∈ (T.erase k).erase l ∧ root a ∈ (T.erase k).erase l)
    (worstCase : ∀ i, i ≠ k → i ≠ l → K i ⊆ ({i,l} : Finset V) → i ∈ S) :
    let W := (univ : Finset V).powersetCard 5
    0 ≤ ∑ T ∈ W, if k ∈ T then balance C k T else 0 := by
  classical
  let n := Fintype.card V
  let W := (univ : Finset V).powersetCard 5
  let U := ((univ : Finset V).erase k).erase l
  let A := W.filter (fun T => k ∈ T)
  let B := A.filter (fun T => l ∈ T)
  let D := A.filter (fun T => l ∉ T)
  let dense (T : Finset V) := 6 ≤ (omits C k T).card
  let worst (T : Finset V) := (contains C k T).card + 3 ≤ (omits C k T).card
  let f (T : Finset V) := (T.erase k).erase l
  let E := (B.filter dense).image f
  let H := (B.filter worst).image f
  have back (T : Finset V) (ht : T ∈ B) : insert k (insert l (f T)) = T := by
    have hk : k ∈ T := (mem_filter.mp (mem_filter.mp ht).1).2
    have hl : l ∈ T := (mem_filter.mp ht).2
    dsimp [f]
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,hl⟩),insert_erase hk]
  have inj : Set.InjOn f ↑B := by
    intro T ht L hl e
    exact (back T ht).symm.trans ((congrArg (fun R => insert k (insert l R)) e).trans (back L hl))
  have outsider {T : Finset V} {i : V} (h : i ∈ f T) : i ≠ k ∧ i ≠ l ∧ i ∈ T := by
    obtain ⟨il,ik,it⟩ := (mem_erase.mp h).imp_right mem_erase.mp
    exact ⟨ik,il,it⟩
  have u (i : V) (ik : i ≠ k) (il : i ≠ l) : i ∈ U :=
    mem_erase.mpr ⟨il,mem_erase.mpr ⟨ik,mem_univ _⟩⟩
  have data (T : Finset V) (ht : T ∈ B) : k ∈ T ∧ l ∈ T ∧ T.card = 5 ∧ (f T).card = 3 := by
    have kt : k ∈ T := (mem_filter.mp (mem_filter.mp ht).1).2
    have lt : l ∈ T := (mem_filter.mp ht).2
    have tc : T.card = 5 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
    refine ⟨kt,lt,tc,?_⟩
    dsimp [f]
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,lt⟩),card_erase_of_mem kt,tc]
  have eSub : E ⊆ U.powersetCard 3 := by
    intro R hr
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hr
    apply mem_powersetCard.mpr
    exact ⟨fun i hi => u i (outsider hi).1 (outsider hi).2.1,
      (data T (mem_filter.mp ht).1).2.2.2⟩
  have hSub : H ⊆ S.powersetCard 3 := by
    intro R hr
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨kt,lt,tc,fc⟩ := data T (mem_filter.mp ht).1
    have hw := asymmetric_five_worst C bot K core k l ne pair single out T tc.le kt lt
      (mem_filter.mp ht).2
    refine mem_powersetCard.mpr ⟨?_,fc⟩
    intro i ih
    exact worstCase i (outsider ih).1 (outsider ih).2.1 (hw.2.2.2.2.1 i ih)
  have eCases (R : Finset V) (hr : R ∈ E) :
      R ⊆ S ∨ ∃ a ∈ F, a ∈ R ∧ root a ∈ R := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨kt,lt,tc,_⟩ := data T (mem_filter.mp ht).1
    have h := asymmetric_dense_active C bot K core k l ne pair single out T tc.le kt lt
      (mem_filter.mp ht).2
    exact denseCase T kt lt tc h.2.1 h.2.2
  have uc : U.card = n - 2 := by
    simp only [U,n,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ l⟩),
      card_erase_of_mem (mem_univ k),card_univ,Nat.sub_sub]
  have cnt := outsider_triples_budget U S F root n Q.card lo hi uc qs sc fc
    (fun a ha => by
      obtain ⟨ak,al,rk,rl,ar⟩ := foreign a ha
      exact ⟨u a ak al,u (root a) rk rl,ar⟩) E H eSub hSub eCases
  have ec : E.card = (B.filter dense).card := card_image_of_injOn
    (inj.mono (fun _ h => (mem_filter.mp h).1))
  have hc : H.card = (B.filter worst).card := card_image_of_injOn
    (inj.mono (fun _ h => (mem_filter.mp h).1))
  rw [ec,hc] at cnt
  have rCnt : (2 : ℝ) * (B.filter dense).card + (B.filter worst).card ≤
      ((n - 2).choose 4 : ℝ) + Q.card * (n - 3).choose 3 := by exact_mod_cast cnt
  have loss (T : Finset V) (ht : T ∈ B) :
      (if dense T then (-2 : ℝ) else 0) + (if worst T then (-1 : ℝ) else 0) ≤ balance C k T := by
    obtain ⟨kt,lt,tc,_⟩ := data T ht
    have three := asymmetric_five_counts C bot K core k l ne pair single out T tc.le kt lt
    have zero : ¬ dense T → (omits C k T).card ≤ (contains C k T).card := by
      intro h
      change ¬ 6 ≤ (omits C k T).card at h
      obtain ⟨rs,upper,lower⟩ :=
        asymmetric_five_count_bounds C bot K core k l ne pair single out T tc.le kt lt
      let R := (((T.erase k).erase l).filter (fun i => K i ⊆ T)).image K
      change R.card ≤ 3 at rs
      change (omits C k T).card ≤ 2 ^ R.card at upper
      change R.card + 2 ≤ (contains C k T).card at lower
      interval_cases e : R.card <;> simp [e] at upper lower <;> omega
    by_cases hd : dense T
    · by_cases hw : worst T
      · have h : ((omits C k T).card : ℝ) ≤ (contains C k T).card + 3 := by exact_mod_cast three
        simp only [hd,hw,if_true,balance]
        linarith
      · change ¬ (contains C k T).card + 3 ≤ (omits C k T).card at hw
        have two : (omits C k T).card ≤ (contains C k T).card + 2 := by omega
        have h : ((omits C k T).card : ℝ) ≤ (contains C k T).card + 2 := by exact_mod_cast two
        simp only [hd,show ¬ worst T from hw,if_true,if_false,balance]
        linarith
    · have h : ((omits C k T).card : ℝ) ≤ (contains C k T).card := by exact_mod_cast zero hd
      by_cases hw : worst T <;> simp only [hd,hw,if_true,if_false,balance] <;> linarith
  have hLoss := sum_le_sum loss
  rw [sum_add_distrib,← sum_filter,← sum_filter] at hLoss
  simp only [sum_const,nsmul_eq_mul] at hLoss
  have gain := root_free_uniform_gain C bot K core k l ne pair Q kq lq sq
  change ((n - 2).choose 4 : ℝ) + Q.card * (n - 3).choose 3 ≤ ∑ T ∈ D, balance C k T at gain
  change 0 ≤ ∑ T ∈ W, if k ∈ T then balance C k T else 0
  rw [← sum_filter, ← sum_filter_add_sum_filter_not A (fun T => l ∈ T)]
  change 0 ≤ (∑ T ∈ B, balance C k T) + ∑ T ∈ D, balance C k T
  linarith

#print axioms small_group_window_balance
end UnionClosedBoundary
