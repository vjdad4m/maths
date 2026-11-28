import FifthDegree

namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- If every nonempty pattern uses the same root and all root pairs occur,
summing over the non-root columns makes each small window nonnegative. -/
theorem common_root_window_mass
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (r : V)
    (root : ∀ A ∈ C, A.Nonempty → r ∈ A)
    (sr : {r} ∈ C) (pairs : ∀ k ≠ r, {k,r} ∈ C)
    (T : Finset V) (small : T.card ≤ 5) :
    0 ≤ ∑ k ∈ T.erase r, balance C k T := by
  classical
  let Q := (C.filter fun A => r ∈ A).image (fun A => A.erase r)
  have base : ∅ ∈ Q := mem_image.mpr ⟨{r},mem_filter.mpr ⟨sr,by simp⟩,by simp⟩
  by_cases rt : r ∈ T
  · have qs : ∀ k ∈ T.erase r, {k} ∈ Q := by
      intro k hk
      have kr := (mem_erase.mp hk).1
      refine mem_image.mpr ⟨{k,r},mem_filter.mpr ⟨pairs k kr,by simp⟩,?_⟩
      ext i
      simp only [mem_erase,mem_insert,mem_singleton]
      aesop
    have ts : (T.erase r).card ≤ 4 := by
      have := card_erase_of_mem rt
      omega
    have counts (k : V) (kr : k ≠ r) :
        (contains C k T).card = (contains Q k (T.erase r)).card + 1 ∧
        (omits C k T).card = (omits Q k (T.erase r)).card := by
      have equiv (A : Finset V) (ar : r ∈ A) :
          A.erase r ⊆ T.erase r ↔ A ⊆ T := by
        constructor
        · intro sub i hi
          by_cases ir : i = r
          · exact ir.symm ▸ rt
          · exact (mem_erase.mp (sub (mem_erase.mpr ⟨ir,hi⟩))).2
        · intro sub i hi
          exact mem_erase.mpr ⟨(mem_erase.mp hi).1,sub (mem_erase.mp hi).2⟩
      have im (p : Finset V → Prop) [DecidablePred p]
          (hp : ∀ A, p (A.erase r) ↔ p A) :
          ((C.filter fun A => A ⊆ T ∧ p A).filter fun A => r ∈ A).image
              (fun A => A.erase r) =
            Q.filter (fun A => A ⊆ T.erase r ∧ p A) := by
        ext S
        constructor
        · intro hS
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
          obtain ⟨hA,ar⟩ := mem_filter.mp hA
          obtain ⟨ac,at',ap⟩ := mem_filter.mp hA
          exact mem_filter.mpr ⟨mem_image.mpr ⟨A,mem_filter.mpr ⟨ac,ar⟩,rfl⟩,
            (equiv A ar).2 at',(hp A).2 ap⟩
        · intro hS
          obtain ⟨hS,st,sp⟩ := mem_filter.mp hS
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
          obtain ⟨ac,ar⟩ := mem_filter.mp hA
          exact mem_image.mpr ⟨A,mem_filter.mpr
            ⟨mem_filter.mpr ⟨ac,(equiv A ar).1 st,(hp A).1 sp⟩,ar⟩,rfl⟩
      have inj (p : Finset V → Prop) [DecidablePred p] :
          Set.InjOn (fun A : Finset V => A.erase r)
            ↑((C.filter fun A => A ⊆ T ∧ p A).filter fun A => r ∈ A) := by
        intro A hA B hB eq
        have ar := (mem_filter.mp (show A ∈ _ from hA)).2
        have br := (mem_filter.mp (show B ∈ _ from hB)).2
        change A.erase r = B.erase r at eq
        rw [← insert_erase ar,← insert_erase br,eq]
      have hneg := im (fun A => k ∉ A) (fun A => by simp [kr])
      have hpos := im (fun A => k ∈ A) (fun A => by simp [kr])
      have negparts : (contains C k T).filter (fun A => r ∉ A) = {∅} := by
        ext A
        constructor
        · intro hA
          obtain ⟨hA,rn⟩ := mem_filter.mp hA
          exact mem_singleton.mpr (not_nonempty_iff_eq_empty.mp
            (fun n => rn (root A (mem_filter.mp hA).1 n)))
        · intro hA
          rw [mem_singleton.mp hA]
          exact mem_filter.mpr ⟨mem_filter.mpr
            ⟨bot,empty_subset _,not_mem_empty _⟩,not_mem_empty _⟩
      have posparts : (omits C k T).filter (fun A => r ∉ A) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro A ha
        obtain ⟨ha,rn⟩ := mem_filter.mp ha
        obtain ⟨ac,_,ka⟩ := mem_filter.mp ha
        exact rn (root A ac ⟨k,ka⟩)
      have en := congrArg Finset.card hneg
      rw [card_image_of_injOn (inj (fun A => k ∉ A))] at en
      have ep := congrArg Finset.card hpos
      rw [card_image_of_injOn (inj (fun A => k ∈ A))] at ep
      have cn := filter_card_add_filter_neg_card_eq_card (s := contains C k T) (fun A => r ∈ A)
      have cp := filter_card_add_filter_neg_card_eq_card (s := omits C k T) (fun A => r ∈ A)
      rw [negparts,card_singleton] at cn
      rw [posparts,card_empty] at cp
      change ((contains C k T).filter fun A => r ∈ A).card = (contains Q k (T.erase r)).card at en
      change ((omits C k T).filter fun A => r ∈ A).card = (omits Q k (T.erase r)).card at ep
      omega
    have smaller := fourth_mass_of_singletons Q base (T.erase r) qs ts
    apply le_trans smaller
    apply sum_le_sum
    intro k hk
    obtain ⟨hn,hp⟩ := counts k (mem_erase.mp hk).1
    unfold balance
    rw [hn,hp,Nat.cast_add,Nat.cast_one]
    exact sub_le_sub_right (le_add_of_nonneg_right zero_le_one) _
  · apply sum_nonneg
    intro k _
    have h0 : omits C k T = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro A ha
      obtain ⟨ac,sub,ka⟩ := mem_filter.mp ha
      exact rt (sub (root A ac ⟨k,ka⟩))
    simp [balance,h0]

#print axioms common_root_window_mass
/-- Phan’s exact inequality within five of the top degree for a common prerequisite. -/
theorem phan_fifth_common_root [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (r : V) (other : ∃ k : V, k ≠ r)
    (root : ∀ A ∈ F.image compl, A.Nonempty → r ∈ A)
    (sr : {r} ∈ F.image compl)
    (pairs : ∀ k ≠ r, {k,r} ∈ F.image compl)
    (m : ℕ) (near : Fintype.card V ≤ m+5) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  -- The transport from complements to coefficient counts uses only the image
  -- of F. A hypothesis on that image is enough for the window bound.
  apply phan_of_coefficients F m x
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  let W := (univ : Finset V).powersetCard m
  have small : ∀ T ∈ W.image compl, T.card ≤ 5 := by
    intro T hT
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
    rw [card_compl,(mem_powersetCard.mp hB).2]
    omega
  let P := (univ : Finset V).erase r
  have hn : P.Nonempty := by
    obtain ⟨k,kr⟩ := other
    exact ⟨k,mem_erase.mpr ⟨kr,mem_univ k⟩⟩
  have inside : ∀ T : Finset V, P ∩ T = T.erase r := by
    intro T
    ext k
    simp [P,and_comm]
  obtain ⟨k,hk⟩ := averaged (C := F.image compl) P hn
    (W.image compl) (fun T => ∏ i ∈ Tᶜ, x i)
    (fun T _ => Finset.prod_nonneg fun i _ => hx i)
    (fun T ht => by
      rw [inside]
      exact common_root_window_mass _ bot r root sr pairs T (small T ht))
  rw [Finset.sum_image (fun _ _ _ _ e => compl_injective e)] at hk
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

#print axioms phan_fifth_common_root
end UnionClosedBoundary
