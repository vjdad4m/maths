import FifthGroup
import FifthEligible

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem choose_group_bound (n : ℕ) :
    3 * (n - 4).choose 3 ≤ (n - 2).choose 4 := by
  by_cases big : 17 ≤ n
  · let b := n - 2
    have e := Nat.choose_succ_right_eq b 3
    change b.choose 4 * 4 = b.choose 3 * (b - 3) at e
    have h := Nat.mul_le_mul_left (b.choose 3) (show 12 ≤ b - 3 by dsimp [b]; omega)
    have mon : (n - 4).choose 3 ≤ b.choose 3 :=
      Nat.choose_le_choose 3 (by dsimp [b]; omega)
    change 3 * (n - 4).choose 3 ≤ b.choose 4
    omega
  · interval_cases n <;> decide

/-- At least three dependents of a common prerequisite suffice for the
group budget when weights are uniform, at every order. -/
theorem uniform_dependent_group_budget (P : Finset V) (l : V) (lp : l ∉ P)
    (p3 : 3 ≤ P.card) (c : ℝ) (nc : 0 ≤ c) :
    let W := (univ : Finset V).powersetCard 5
    3 * (∑ _T ∈ W.filter (fun T => l ∈ T ∧ (P ∩ T).card = 1), c)
      ≤ ∑ T ∈ W.filter (fun T => l ∉ T), c * (P ∩ T).card := by
  classical
  let W := (univ : Finset V).powersetCard 5
  let A := W.filter (fun T => l ∈ T ∧ (P ∩ T).card = 1)
  let D := W.filter (fun T => l ∉ T)
  let U := (univ : Finset V) \ insert l P
  have cu : U.card ≤ Fintype.card V - 4 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (insert l P))
    rw [card_insert_of_not_mem lp,card_univ] at h
    change U.card + (P.card + 1) = Fintype.card V at h
    omega
  have leftk (k : V) (kp : k ∈ P) :
      (A.filter (fun T => k ∈ T)).card ≤ (Fintype.card V - 4).choose 3 := by
    let f := fun T : Finset V => (T.erase k).erase l
    have ne : k ≠ l := fun h => lp (h ▸ kp)
    have facts (T : Finset V) (ht : T ∈ A.filter (fun T => k ∈ T)) :
        T.card = 5 ∧ l ∈ T ∧ k ∈ T ∧ P ∩ T = {k} := by
      have ha : T ∈ A := (mem_filter.mp ht).1
      have kt : k ∈ T := (mem_filter.mp ht).2
      have hw : T ∈ W := (mem_filter.mp ha).1
      have hrest : l ∈ T ∧ (P ∩ T).card = 1 := (mem_filter.mp ha).2
      obtain ⟨lt,one⟩ := hrest
      obtain ⟨i,hi⟩ := card_eq_one.mp one
      have ki : k = i := mem_singleton.mp (hi ▸ mem_inter.mpr ⟨kp,kt⟩)
      refine ⟨(mem_powersetCard.mp hw).2,lt,kt,?_⟩
      simpa only [ki] using hi
    have recover (T : Finset V) (ht : T ∈ A.filter (fun T => k ∈ T)) :
        insert k (insert l (f T)) = T := by
      have ⟨_,lt,kt,_⟩ := facts T ht
      dsimp [f]
      rw [insert_erase (mem_erase.mpr ⟨ne.symm,lt⟩),insert_erase kt]
    have inj : Set.InjOn f ↑(A.filter (fun T => k ∈ T)) := by
      intro S hs T ht eq
      exact (recover S hs).symm.trans ((congrArg (fun R => insert k (insert l R)) eq).trans (recover T ht))
    have sub : (A.filter (fun T => k ∈ T)).image f ⊆ U.powersetCard 3 := by
      intro R hr
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hr
      have ⟨sz,lt,kt,inter⟩ := facts T ht
      apply mem_powersetCard.mpr
      constructor
      · intro i hi
        have ⟨il,ik,it⟩ := (mem_erase.mp hi).imp_right mem_erase.mp
        apply mem_sdiff.mpr
        refine ⟨mem_univ _,?_⟩
        simp only [mem_insert,not_or]
        exact ⟨il,fun ip => ik (mem_singleton.mp (inter ▸ mem_inter.mpr ⟨ip,it⟩))⟩
      · dsimp [f]
        rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,lt⟩),card_erase_of_mem kt,sz]
    have h := card_le_card sub
    rw [card_image_of_injOn inj,card_powersetCard] at h
    exact h.trans (Nat.choose_le_choose 3 cu)
  have sumInter (E : Finset (Finset V)) :
      (∑ T ∈ E, (P ∩ T).card) = ∑ k ∈ P, (E.filter (fun T => k ∈ T)).card := by
    have cnt (T : Finset V) : (P ∩ T).card = ∑ k ∈ P, if k ∈ T then 1 else 0 := by
      rw [← sum_filter,filter_mem_eq_inter]
      simp
    have cnt' (k : V) : (E.filter (fun T => k ∈ T)).card =
        ∑ T ∈ E, if k ∈ T then 1 else 0 := by
      rw [← sum_filter]
      simp
    simp only [cnt,cnt']
    exact sum_comm
  have ca : A.card ≤ P.card * (Fintype.card V - 4).choose 3 := by
    have eq : A.card = ∑ T ∈ A, (P ∩ T).card := by
      simp only [card_eq_sum_ones] -- this also unfolds the integrand card
      apply sum_congr rfl
      intro T ht
      simp [(mem_filter.mp ht).2.2]
    rw [eq,sumInter]
    exact (sum_le_sum leftk).trans_eq (by simp)
  have cd : (∑ T ∈ D, (P ∩ T).card) = P.card * (Fintype.card V - 2).choose 4 := by
    rw [sumInter]
    calc
      _ = ∑ _ ∈ P, (Fintype.card V - 2).choose 4 := by
        apply sum_congr rfl
        intro k kp
        have ne : k ≠ l := fun h => lp (h ▸ kp)
        rw [show D.filter (fun T => k ∈ T) = (W.filter (fun T => k ∈ T)).filter (fun T => l ∉ T) by
          ext T
          simp [D,and_assoc,and_left_comm,and_comm]]
        exact (two_window_cards k l ne).2
      _ = _ := by simp
  change 3 * (∑ _ ∈ A, c) ≤ ∑ T ∈ D, c * (P ∩ T).card
  have h : 3 * A.card ≤ ∑ T ∈ D, (P ∩ T).card := by
    rw [cd]
    calc
      _ ≤ 3 * (P.card * (Fintype.card V - 4).choose 3) := Nat.mul_le_mul_left _ ca
      _ = P.card * (3 * (Fintype.card V - 4).choose 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (choose_group_bound _)
  have hh : (3 : ℝ) * A.card ≤ ∑ T ∈ D, ((P ∩ T).card : ℝ) := by exact_mod_cast h
  rw [← mul_sum]
  simp only [sum_const,nsmul_eq_mul]
  calc
    _ = c * (3 * A.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh nc

#print axioms uniform_dependent_group_budget

/-- Equal weights: three or more dependents of a common prerequisite
give a witness for the original degree-`n - 5` inequality at every order. -/
theorem phan_fifth_uniform_group [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : ℝ) (nx : 0 ≤ x)
    (K : V → Finset V) (core : ∀ i, IsCore (F.image compl) i (K i))
    (P : Finset V) (p3 : 3 ≤ P.card) (l : V) (lp : l ∉ P)
    (single : K l = {l}) (dep : ∀ k ∈ P, K k = {k,l})
    (out : ∀ i, i ∉ P → i ≠ l → ∀ k ∈ P, k ∉ K i) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ _i ∈ B, x) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ _i ∈ B, x := by
  classical
  have pn : P.Nonempty := card_pos.mp (by omega)
  apply phan_fifth_group_budget F top m degree (fun _ => x) (fun _ => nx)
    K core P pn l lp single dep out
  let W := (univ : Finset V).powersetCard 5
  have value (T : Finset V) (ht : T ∈ W) : (∏ _i ∈ Tᶜ, x) = x ^ m := by
    rw [prod_const,card_compl,(mem_powersetCard.mp ht).2]
    congr 1
    omega
  change 3 * (∑ T ∈ W.filter _, ∏ _i ∈ Tᶜ, x) ≤ ∑ T ∈ W.filter _, (∏ _i ∈ Tᶜ, x) * (P ∩ T).card
  rw [sum_congr rfl (fun T ht => value T (mem_filter.mp ht).1),
    sum_congr rfl (fun T ht => congrArg (· * ((P ∩ T).card : ℝ)) (value T (mem_filter.mp ht).1))]
  exact uniform_dependent_group_budget P l lp p3 (x ^ m) (pow_nonneg nx m)

#print axioms phan_fifth_uniform_group
end UnionClosedBoundary
