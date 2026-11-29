import FifthProduct

namespace UnionClosedBoundary
open Finset

/-- Numerical core of the equal-weight small-group test. The singleton
count is `s`. The ordinary outsider pool has size at most `min (s+1) (n-2)`;
there are at most `min (2*s) (n-2-s)` foreign dependents. -/
theorem fifth_small_group_numeric (n s : ℕ) (lo : 8 ≤ n) (hi : n ≤ 16)
    (hs : s ≤ n - 2) :
    let H := (min (s + 1) (n - 2)).choose 3
    let D := min ((n - 2).choose 3) (H + min (2 * s) (n - 2 - s) * (n - 4))
    2 * D + H ≤ (n - 2).choose 4 + s * (n - 3).choose 3 := by
  interval_cases n <;> interval_cases s <;> decide

#print axioms fifth_small_group_numeric

variable {V : Type*} [DecidableEq V]

/-- For a fixed pair of distinct elements in an outsider pool, there are
at most `|U| - 2` triples containing the pair. -/
theorem anchored_triples_le (U : Finset V) (a b : V)
    (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) :
    ((U.powersetCard 3).filter fun R => a ∈ R ∧ b ∈ R).card ≤ U.card - 2 := by
  classical
  let A := (U.powersetCard 3).filter fun R => a ∈ R ∧ b ∈ R
  let f (R : Finset V) := (R.erase a).erase b
  have back (R : Finset V) (hr : R ∈ A) : insert a (insert b (f R)) = R := by
    have h : a ∈ R ∧ b ∈ R := (mem_filter.mp hr).2
    dsimp [f]
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,h.2⟩),insert_erase h.1]
  have inj : Set.InjOn f ↑A := by
    intro R hr S hs e
    exact (back R hr).symm.trans ((congrArg (fun Q => insert a (insert b Q)) e).trans (back S hs))
  have incl : A.image f ⊆ ((U.erase a).erase b).powersetCard 1 := by
    intro R hr
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hr
    have hS := mem_powersetCard.mp (mem_filter.mp hs).1
    have h : a ∈ S ∧ b ∈ S := (mem_filter.mp hs).2
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro i hi
      have ⟨ib,ia,it⟩ := (mem_erase.mp hi).imp_right mem_erase.mp
      exact mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,hS.1 it⟩⟩
    · dsimp [f]
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,h.2⟩),card_erase_of_mem h.1,hS.2]
  have bound := card_le_card incl
  rw [card_image_of_injOn inj,card_powersetCard,Nat.choose_one_right,
    card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha] at bound
  simpa only [Nat.sub_sub] using bound

/-- A triple either lies wholly in the ordinary pool or contains a
foreign dependent and its designated prerequisite. The count does
not require the different foreign-dependent charges to be disjoint. -/
theorem outsider_triples_le (U S F : Finset V) (root : V → V)
    (foreign : ∀ a ∈ F, a ∈ U ∧ root a ∈ U ∧ a ≠ root a)
    (A : Finset (Finset V)) (hA : A ⊆ U.powersetCard 3)
    (cases : ∀ R ∈ A, R ⊆ S ∨ ∃ a ∈ F, a ∈ R ∧ root a ∈ R) :
    A.card ≤ min (U.card.choose 3) (S.card.choose 3 + F.card * (U.card - 2)) := by
  classical
  apply le_min (by simpa only [card_powersetCard] using card_le_card hA)
  let E (a : V) := (U.powersetCard 3).filter fun R => a ∈ R ∧ root a ∈ R
  have inc : A ⊆ S.powersetCard 3 ∪ F.biUnion E := by
    intro R hr
    apply mem_union.mpr
    rcases cases R hr with incl | ⟨a,ha,ar,rr⟩
    · exact Or.inl (mem_powersetCard.mpr ⟨incl,(mem_powersetCard.mp (hA hr)).2⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hA hr,ar,rr⟩⟩)
  calc
    A.card ≤ _ := card_le_card inc
    _ ≤ (S.powersetCard 3).card + (F.biUnion E).card := card_union_le _ _
    _ ≤ S.card.choose 3 + F.card * (U.card - 2) := by
      rw [card_powersetCard]
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ a ∈ F, (E a).card := card_biUnion_le
        _ ≤ ∑ _a ∈ F, (U.card - 2) := by
          apply sum_le_sum
          intro a ha
          obtain ⟨au,ru,ne⟩ := foreign a ha
          exact anchored_triples_le U a (root a) au ru ne
        _ = _ := by simp

#print axioms anchored_triples_le
#print axioms outsider_triples_le

/-- The simplified count handles both levels of the uniform loss budget
for orders 8 through 16. The expensive triples are drawn from the dense
class, and the extra charge applies only inside the ordinary pool. -/
theorem outsider_triples_budget (U S F : Finset V) (root : V → V)
    (n s : ℕ) (lo : 8 ≤ n) (hi : n ≤ 16) (uCard : U.card = n - 2)
    (hs : s ≤ n - 2) (sCard : S.card ≤ min (s + 1) (n - 2))
    (fCard : F.card ≤ min (2 * s) (n - 2 - s))
    (foreign : ∀ a ∈ F, a ∈ U ∧ root a ∈ U ∧ a ≠ root a)
    (A B : Finset (Finset V)) (hA : A ⊆ U.powersetCard 3)
    (hB : B ⊆ S.powersetCard 3)
    (cases : ∀ R ∈ A, R ⊆ S ∨ ∃ a ∈ F, a ∈ R ∧ root a ∈ R) :
    2 * A.card + B.card ≤ (n - 2).choose 4 + s * (n - 3).choose 3 := by
  let H := (min (s + 1) (n - 2)).choose 3
  have sb : S.card.choose 3 ≤ H := Nat.choose_le_choose 3 sCard
  have boundB : B.card ≤ H := by
    apply le_trans (card_le_card hB)
    simpa only [card_powersetCard] using sb
  have boundA := outsider_triples_le U S F root foreign A hA cases
  rw [uCard,Nat.sub_sub] at boundA
  have mono : S.card.choose 3 + F.card * (n - 4) ≤
      H + min (2 * s) (n - 2 - s) * (n - 4) :=
    Nat.add_le_add sb (Nat.mul_le_mul_right _ fCard)
  have boundD := boundA.trans (min_le_min_left ((n - 2).choose 3) mono)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 boundD) boundB).trans
    (fifth_small_group_numeric n s lo hi hs)

#print axioms outsider_triples_budget

/-- Six patterns containing the dependent force a full outsider triple
whose cores are available and distinct. -/
theorem asymmetric_dense_active
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (out : ∀ i, i ≠ k → i ≠ l → k ∉ K i)
    (T : Finset V) (sz : T.card ≤ 5) (kt : k ∈ T) (lt : l ∈ T)
    (dense : 6 ≤ (omits C k T).card) :
    let U := (T.erase k).erase l
    U.card = 3 ∧ (∀ i ∈ U, K i ⊆ T) ∧ Set.InjOn K ↑U := by
  classical
  let U := (T.erase k).erase l
  let I := U.filter fun i => K i ⊆ T
  let R := I.image K
  obtain ⟨rle,upper,_⟩ := asymmetric_five_count_bounds C bot K core k l ne
    pair single out T sz kt lt
  change R.card ≤ 3 at rle
  change (omits C k T).card ≤ 2 ^ R.card at upper
  have r3 : R.card = 3 := by
    interval_cases e : R.card <;> norm_num [e] at upper <;> omega
  have uc : U.card ≤ 3 := by
    dsimp [U]
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,lt⟩),card_erase_of_mem kt]
    omega
  have first : R.card ≤ I.card := card_image_le
  have sub : I ⊆ U := filter_subset _ _
  have second := card_le_card sub
  have eq : I = U := eq_of_subset_of_card_le sub (by omega)
  have imageEq : R.card = I.card := by omega
  have inj : Set.InjOn K ↑I := injOn_of_card_image_eq imageEq
  rw [eq] at inj
  change U.card = 3 ∧ (∀ i ∈ U, K i ⊆ T) ∧ Set.InjOn K ↑U
  refine ⟨by omega,?_,inj⟩
  intro i hi
  have ii : i ∈ I := eq.symm ▸ hi
  exact (mem_filter.mp ii).2

/-- The baseline root-free credit is improved by one for each singleton
core visible in the window besides the dependent. -/
theorem asymmetric_singleton_gain
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ u, IsCore C u (K u))
    (k l : V) (pair : K k = {k,l})
    (Q : Finset V) (kq : k ∉ Q) (sq : ∀ i ∈ Q, K i = {i})
    (T : Finset V) (lt : l ∉ T) :
    (omits C k T).card + (1 + (Q ∩ T).card) ≤ (contains C k T).card := by
  classical
  have zero : omits C k T = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro S hs
    obtain ⟨hc,sub,hk⟩ := mem_filter.mp hs
    have h := (core k).2.2 _ hc hk
    rw [pair] at h
    exact lt (sub (h (by simp)))
  let f : V → Finset V := fun i => {i}
  let B := (Q ∩ T).image f
  have sub : insert ∅ B ⊆ contains C k T := by
    intro S hs
    rcases mem_insert.mp hs with e | e
    · subst S
      exact mem_filter.mpr ⟨bot,empty_subset _,not_mem_empty _⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      have ⟨iq,it⟩ := mem_inter.mp hi
      change ({i} : Finset V) ∈ contains C k T
      exact mem_filter.mpr ⟨sq i iq ▸ (core i).1,singleton_subset_iff.mpr it,
        fun h => kq ((mem_singleton.mp h).symm ▸ iq)⟩
  have ze : (∅ : Finset V) ∉ B := by simp [B,f]
  have inj : Function.Injective f := by
    intro a b h
    change ({a} : Finset V) = {b} at h
    exact mem_singleton.mp (h ▸ mem_singleton_self a)
  have bound := card_le_card sub
  rw [card_insert_of_not_mem ze,card_image_of_injective _ inj] at bound
  rw [zero,card_empty]
  omega

#print axioms asymmetric_dense_active
#print axioms asymmetric_singleton_gain
end UnionClosedBoundary
