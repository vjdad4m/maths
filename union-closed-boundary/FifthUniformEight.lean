import FifthSmallWindow
import FifthGroupUniform

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
private theorem small_core_shape (C : Finset (Finset V))
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    (i : V) :
    K i = {i} ∨ (∃ j, i ≠ j ∧ K i = {i,j} ∧ K j = {j}) ∨
      ∃ j ∈ K i, j ≠ i ∧ K j = K i := by
  classical
  have ii : i ∈ K i := (core i).2.1
  by_cases h : K i = {i}
  · exact Or.inl h
  obtain ⟨j,jm,jn⟩ : ∃ j ∈ K i, j ≠ i := by
    by_contra no
    push_neg at no
    exact h (Subset.antisymm (fun j hj => mem_singleton.mpr (no j hj)) (singleton_subset_iff.mpr ii))
  by_cases e : K j = K i
  · exact Or.inr (Or.inr ⟨j,jm,jn,e⟩)
  have inc : K j ⊆ K i := (core j).2.2 _ (core i).1 jm
  have jlt : (K j).card < (K i).card :=
    lt_of_le_of_ne (card_le_card inc) (fun eq => e (eq_of_subset_of_card_le inc eq.ge))
  have J : 0 < (K j).card := card_pos.mpr ⟨j,(core j).2.1⟩
  have I2 : (K i).card = 2 := by
    have a := up i
    have b : (K i).card ≠ 3 := fun z => e (sym3 i j z jm)
    omega
  have ij : i ≠ j := jn.symm
  have pair : K i = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨ii,singleton_subset_iff.mpr jm⟩
    · rw [I2,card_pair ij]
  have sing : K j = {j} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (core j).2.1)
    rw [card_singleton]
    omega
  exact Or.inr (Or.inl ⟨j,ij,pair,sing⟩)

omit [Fintype V] in
private theorem small_core_pair_avoided (C : Finset (Finset V))
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    {k l : V} (ne : k ≠ l) (pair : K k = {k,l}) :
    ∀ i, i ≠ k → i ≠ l → k ∉ K i := by
  intro i ik il km
  have inc := (core k).2.2 _ (core i).1 km
  have ni : i ∉ K k := by simp [pair,ik,il]
  have h := card_le_card (insert_subset_iff.mpr ⟨(core i).2.1,inc⟩)
  rw [card_insert_of_not_mem ni,pair,card_pair ne] at h
  have a := up i
  have b := sym3 i k (by omega) km
  exact ni (b ▸ (core i).2.1)

private def deps (K : V → Finset V) (r : V) : Finset V := by
  classical
  exact univ.filter (fun i => i ≠ r ∧ K i = {i,r})

private theorem mem_deps {K : V → Finset V} {r i : V} :
    i ∈ deps K r ↔ i ≠ r ∧ K i = {i,r} := by
  classical
  simp [deps]

omit [Fintype V] in
private theorem pair_unique {K : V → Finset V} {i r j : V}
    (ir : i ≠ r) (a : K i = {i,r}) (b : K i = {i,j}) : r = j := by
  have h : r ∈ K i := by rw [a]; simp
  rw [b,mem_insert,mem_singleton] at h
  exact h.resolve_left ir.symm

private theorem uniform_small_pair_balance
    (C : Finset (Finset V)) (bot : ∅ ∈ C)
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    (cap : ∀ r, K r = {r} → (deps K r).card ≤ 2)
    (k l : V) (ne : k ≠ l) (pair : K k = {k,l}) (single : K l = {l})
    (lo : 8 ≤ Fintype.card V) (hi : Fintype.card V ≤ 16) :
    0 ≤ ∑ T ∈ (univ : Finset V).powersetCard 5, if k ∈ T then balance C k T else 0 := by
  classical
  let U := ((univ : Finset V).erase k).erase l
  let Q := U.filter (fun i => K i = {i})
  let P := U.filter (fun i => i ∈ deps K l)
  let S := Q ∪ P
  let F := U.filter (fun i => ∃ r ∈ Q, i ∈ deps K r)
  have fmem (i : V) (hi : i ∈ F) : ∃ r ∈ Q, i ∈ deps K r := (mem_filter.mp hi).2
  let root (i : V) : V := if h : i ∈ F then (fmem i h).choose else l
  have rootQ (i : V) (hi : i ∈ F) : root i ∈ Q ∧ i ∈ deps K (root i) := by
    simp only [root,dif_pos hi]
    exact (fmem i hi).choose_spec
  have uData (i : V) : i ∈ U ↔ i ≠ k ∧ i ≠ l := by
    simp [U, and_comm]
  have qData (i : V) : i ∈ Q ↔ i ∈ U ∧ K i = {i} := mem_filter
  have uCard : U.card = Fintype.card V - 2 := by
    simp only [U,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ l⟩),
      card_erase_of_mem (mem_univ k),card_univ,Nat.sub_sub]
  have qsub : Q ⊆ U := filter_subset _ _
  have psub : P ⊆ U := filter_subset _ _
  have fsub : F ⊆ U := filter_subset _ _
  have pc : P.card ≤ 1 := by
    have nk : k ∉ P := fun h => (uData k).mp (psub h) |>.1 rfl
    have pInc : insert k P ⊆ deps K l := by
      apply insert_subset_iff.mpr
      exact ⟨mem_deps.mpr ⟨ne,pair⟩,fun i hi => (mem_filter.mp hi).2⟩
    have cnt := card_le_card pInc
    rw [card_insert_of_not_mem nk] at cnt
    have c := cap l single
    omega
  have sc : S.card ≤ min (Q.card + 1) (Fintype.card V - 2) := by
    apply le_min
    · exact (card_union_le Q P).trans (Nat.add_le_add_left pc _)
    · rw [← uCard]
      exact card_le_card (union_subset qsub psub)
  have fc : F.card ≤ min (2 * Q.card) (Fintype.card V - 2 - Q.card) := by
    apply le_min
    · have sub : F ⊆ Q.biUnion (deps K) := by
        intro i hi
        exact mem_biUnion.mpr (fmem i hi)
      calc
        F.card ≤ (Q.biUnion (deps K)).card := card_le_card sub
        _ ≤ ∑ r ∈ Q, (deps K r).card := card_biUnion_le
        _ ≤ ∑ _r ∈ Q, 2 := sum_le_sum (fun r hr => cap r ((qData r).mp hr).2)
        _ = _ := by simp [Nat.mul_comm]
    · have dj : Disjoint Q F := by
        apply disjoint_left.mpr
        intro i iq iff
        obtain ⟨r,_,h⟩ := fmem i iff
        have ⟨ir,eq⟩ := mem_deps.mp h
        have ki := (qData i).mp iq |>.2
        have : ({i,r} : Finset V).card = ({i} : Finset V).card := congrArg card (eq.symm.trans ki)
        simp [card_pair ir] at this
      have cnt := card_le_card (union_subset qsub fsub)
      rw [card_union_of_disjoint dj,uCard] at cnt
      omega
  have out := small_core_pair_avoided C K core up sym3 ne pair
  apply small_group_window_balance C bot K core k l ne pair single out lo hi Q S F root
  · exact fun h => (uData k).mp (qsub h) |>.1 rfl
  · exact fun h => (uData l).mp (qsub h) |>.2 rfl
  · exact fun i h => (qData i).mp h |>.2
  · rw [← uCard]
    exact card_le_card qsub
  · exact sc
  · exact fc
  · intro i hi
    obtain ⟨ik,il⟩ := (uData i).mp (fsub hi)
    have h := rootQ i hi
    exact ⟨ik,il,(uData _).mp (qsub h.1) |>.1,(uData _).mp (qsub h.1) |>.2,(mem_deps.mp h.2).1⟩
  · intro T _ _ _ active inj
    let R := (T.erase k).erase l
    have toU (i : V) (ir : i ∈ R) : i ∈ U := by
      obtain ⟨il,ik,_⟩ := (mem_erase.mp ir).imp_right mem_erase.mp
      exact (uData i).mpr ⟨ik,il⟩
    by_cases h : R ⊆ S
    · exact Or.inl h
    obtain ⟨i,ir,is⟩ := Finset.not_subset.mp h
    have iu := toU i ir
    rcases small_core_shape C K core up sym3 i with si | ⟨j,ij,ijpair,sj⟩ | ⟨j,ji,jn,je⟩
    · exact False.elim (is (mem_union.mpr (Or.inl ((qData i).mpr ⟨iu,si⟩))))
    · by_cases jl : j = l
      · subst j
        exact False.elim (is (mem_union.mpr (Or.inr (mem_filter.mpr ⟨iu,mem_deps.mpr ⟨ij,ijpair⟩⟩))))
      have jik : j ≠ k := by
        intro e
        exact out i ((uData i).mp iu).1 ((uData i).mp iu).2 (e ▸ (show j ∈ K i by simp [ijpair]))
      have jq : j ∈ Q := (qData j).mpr ⟨(uData j).mpr ⟨jik,jl⟩,sj⟩
      have iff : i ∈ F := mem_filter.mpr ⟨iu,⟨j,jq,mem_deps.mpr ⟨ij,ijpair⟩⟩⟩
      have er : j = root i := pair_unique ij ijpair (mem_deps.mp (rootQ i iff).2).2
      have jr : j ∈ R := mem_erase.mpr ⟨jl,mem_erase.mpr ⟨jik,active i ir (by simp [ijpair])⟩⟩
      exact Or.inr ⟨i,iff,ir,er ▸ jr⟩
    · have nk : j ≠ k := by
        intro eq
        exact out i ((uData i).mp iu).1 ((uData i).mp iu).2 (eq ▸ ji)
      have nl : j ≠ l := by
        intro eq
        have e : K i = {l} := je.symm.trans (eq ▸ single)
        exact ((uData i).mp iu).2 (mem_singleton.mp (e ▸ (core i).2.1))
      have jr : j ∈ R := mem_erase.mpr ⟨nl,mem_erase.mpr ⟨nk,active i ir ji⟩⟩
      exact False.elim (jn (inj jr ir je))
  · intro i ik il inc
    have iu := (uData i).mpr ⟨ik,il⟩
    by_cases h : l ∈ K i
    · have e : K i = {i,l} := Subset.antisymm inc
        (insert_subset_iff.mpr ⟨(core i).2.1,singleton_subset_iff.mpr h⟩)
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨iu,mem_deps.mpr ⟨il,e⟩⟩))
    · have e : K i = {i} := Subset.antisymm
        (fun j hj => mem_singleton.mpr ((mem_insert.mp (inc hj)).resolve_right
          (fun eq => h ((mem_singleton.mp eq) ▸ hj)))) (singleton_subset_iff.mpr (core i).2.1)
      exact mem_union.mpr (Or.inl ((qData i).mpr ⟨iu,e⟩))


/-- For equal weights the fifth-degree window balance holds for every
intersection-closed family on at least eight elements. -/
theorem fifth_uniform_windows_eight [Nonempty V]
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C)
    (lo : 8 ≤ Fintype.card V) (c : ℝ) (nn : 0 ≤ c) :
    ∃ k : V, 0 ≤ ∑ T ∈ (univ : Finset V).powersetCard 5,
      c * (if k ∈ T then balance C k T else 0) := by
  classical
  by_cases large : 17 ≤ Fintype.card V
  · exact fifth_uniform_windows C bot cl large c nn
  have hi : Fintype.card V ≤ 16 := by omega
  let W := (univ : Finset V).powersetCard 5
  have sz (T : Finset V) (hT : T ∈ W) : T.card ≤ 5 := (mem_powersetCard.mp hT).2.le
  have point (k : V) (good : ∀ T ∈ W, (omits C k T).card ≤ (contains C k T).card) :
      0 ≤ ∑ T ∈ W, c * (if k ∈ T then balance C k T else 0) := by
    apply sum_nonneg
    intro T hT
    apply mul_nonneg nn
    split
    · apply sub_nonneg.mpr
      exact_mod_cast good T hT
    · exact le_rfl
  by_cases occ : ∀ k : V, ∃ S ∈ C, k ∈ S
  · choose K core using fun k => core_exists cl k (occ k)
    obtain ⟨a,_,maxK⟩ := (univ : Finset V).exists_max_image (fun k => (K k).card) univ_nonempty
    by_cases big : 4 ≤ (K a).card
    · exact ⟨a,point a (fun T hT => fifth_of_large_core C bot K core a
        (fun j => maxK j (mem_univ _)) big T (sz T hT))⟩
    have up (j : V) : (K j).card ≤ 3 := by have b := maxK j (mem_univ j); omega
    by_cases branch : ∃ i j : V, (K i).card = 3 ∧ j ∈ K i ∧ K j ≠ K i
    · obtain ⟨i,j,hi',hji,hne⟩ := branch
      exact ⟨i,point i (fun T hT => fifth_of_asymmetric_max_core C bot K core i
        (fun u => (up u).trans hi'.ge) hi'.ge j hji hne T (sz T hT))⟩
    have sym3 (i j : V) (i3 : (K i).card = 3) (ji : j ∈ K i) : K j = K i :=
      by
      by_contra ne
      exact branch ⟨i,j,i3,ji,ne⟩
    by_cases sym : ∀ i j : V, j ∈ K i → K j = K i
    · exact fifth_of_symmetric_cores C bot cl K core sym W sz (fun _ => c) (fun _ _ => nn)
    by_cases many : ∃ l, K l = {l} ∧ 3 ≤ (deps K l).card
    · obtain ⟨l,single,three⟩ := many
      let P := deps K l
      have pn : P.Nonempty := card_pos.mp (show 0 < P.card from by change 3 ≤ P.card at three; omega)
      have lp : l ∉ P := fun h => (mem_deps.mp h).1 rfl
      have dep (k : V) (hk : k ∈ P) : K k = {k,l} := (mem_deps.mp hk).2
      have out (i : V) (ip : i ∉ P) (il : i ≠ l) (k : V) (kp : k ∈ P) : k ∉ K i := by
        have ik : i ≠ k := fun e => ip (e.symm ▸ kp)
        exact small_core_pair_avoided C K core up sym3 (mem_deps.mp kp).1 (dep k kp) i ik il
      obtain ⟨k,_,hk⟩ := dependent_group_weighted C bot K core P pn l lp single dep out
        W sz (fun _ => c) (fun _ _ => nn) (uniform_dependent_group_budget P l lp three c nn)
      exact ⟨k,hk⟩
    have cap (l : V) (single : K l = {l}) : (deps K l).card ≤ 2 := by
      by_contra h
      exact many ⟨l,single,by omega⟩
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
      · exact insert_subset_iff.mpr ⟨(core k).2.1,singleton_subset_iff.mpr kl.1⟩
      · rw [card_pair ne,two]
    have single : K l = {l} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (core l).2.1)
        (by simpa using one.le)).symm
    have hk := uniform_small_pair_balance C bot K core up sym3 cap k l ne pair single lo hi
    refine ⟨k,?_⟩
    rw [← mul_sum]
    exact mul_nonneg nn hk
  · obtain ⟨k,nk⟩ := not_forall.mp occ
    refine ⟨k,point k fun T _ => ?_⟩
    have eq : omits C k T = ∅ := eq_empty_iff_forall_not_mem.mpr fun S hS =>
      nk ⟨S,(mem_filter.mp hS).1,(mem_filter.mp hS).2.2⟩
    simp [eq]

#print axioms fifth_uniform_windows_eight

/-- Phan's original equal-weight inequality in degree n−5 for n≥8. -/
theorem phan_fifth_uniform_eight [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : 8 ≤ Fintype.card V) (m : ℕ) (degree : m + 5 = Fintype.card V)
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
  obtain ⟨k,hk⟩ := fifth_uniform_windows_eight (F.image compl) bot closed large (x^m) (pow_nonneg nn _)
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

#print axioms phan_fifth_uniform_eight
end UnionClosedBoundary
