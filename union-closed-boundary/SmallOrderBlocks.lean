import FourthDegree

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- With size at most three, and no asymmetric triple, a core is a
singleton, a two-element dependency onto a singleton, or a mutual block. -/
theorem small_core_block_shape (C : Finset (Finset V))
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    (i : V) :
    K i = {i} ∨ (∃ r, i ≠ r ∧ K i = {i,r} ∧ K r = {r}) ∨
      (2 ≤ (K i).card ∧ ∀ j ∈ K i, K j = K i) := by
  classical
  have ii := (core i).2.1
  by_cases hs : K i = {i}
  · exact Or.inl hs
  have two : 2 ≤ (K i).card := by
    have pos : 0 < (K i).card := card_pos.mpr ⟨i,ii⟩
    by_contra! h
    apply hs
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ii) (by rw [card_singleton]; omega)).symm
  by_cases all : ∀ j ∈ K i, K j = K i
  · exact Or.inr (Or.inr ⟨two,all⟩)
  push_neg at all
  obtain ⟨r,hr,hn⟩ := all
  have ir : i ≠ r := fun h => hn (by rw [← h])
  have sub := (core r).2.2 _ (core i).1 hr
  have lt : (K r).card < (K i).card :=
    lt_of_le_of_ne (card_le_card sub) (fun e => hn (eq_of_subset_of_card_le sub e.ge))
  have not3 : (K i).card ≠ 3 := fun h => hn (sym3 i r h hr)
  have itwo : (K i).card = 2 := by have h := up i; omega
  have rle : (K r).card ≤ 1 := by omega
  refine Or.inr (Or.inl ⟨r,ir,?_,?_⟩)
  · symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨ii,singleton_subset_iff.mpr hr⟩
    · rw [card_pair ir,itwo]
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (core r).2.1)
      (by simpa using rle)).symm

/-- The block key is the singleton root when a core has one, and the
mutual core otherwise. Thus all dependencies of the same root group together. -/
noncomputable def coreBlockKey (K : V → Finset V) (i : V) : Finset V := by
  classical
  exact if (K i).filter (fun r => K r = {r}) = ∅ then K i
    else (K i).filter (fun r => K r = {r})

theorem coreBlockKey_single (K : V → Finset V) {r : V} (hr : K r = {r}) :
    coreBlockKey K r = {r} := by
  classical
  have hf : (K r).filter (fun j => K j = {j}) = {r} := by
    ext j
    simp only [mem_filter,mem_singleton]
    constructor
    · intro h
      simpa only [hr,mem_singleton] using h.1
    · rintro rfl
      exact ⟨by rw [hr]; exact mem_singleton_self _,hr⟩
  simp [coreBlockKey,hf]

theorem coreBlockKey_root (K : V → Finset V) {i r : V} (ne : i ≠ r)
    (hi : K i = {i,r}) (hr : K r = {r}) : coreBlockKey K i = {r} := by
  classical
  have hni : K i ≠ {i} := by
    intro h
    have e : r ∈ K i := hi.symm ▸ (by simp : r ∈ ({i,r} : Finset V))
    rw [h,mem_singleton] at e
    exact ne e.symm
  have hfilter : (K i).filter (fun r => K r = {r}) = {r} := by
    ext j
    by_cases h : j = i
    · subst j
      simp only [mem_filter,mem_singleton,ne,and_false,iff_false]
      exact fun h => hni h.2
    · simp [mem_filter,hi,h]
      exact fun e => by subst j; exact hr
  simp [coreBlockKey,hfilter]

theorem coreBlockKey_mutual (K : V → Finset V) {i : V} (two : 2 ≤ (K i).card)
    (sameCore : ∀ j ∈ K i, K j = K i) : coreBlockKey K i = K i := by
  classical
  have e : (K i).filter (fun r => K r = {r}) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨hji,single⟩ := mem_filter.mp hj
    rw [← sameCore j hji,single,card_singleton] at two
    omega
  simp [coreBlockKey,e]

variable [Fintype V]

noncomputable def coreBlock (K : V → Finset V) (s : Finset V) : Finset V := by
  classical
  exact univ.filter (fun i => coreBlockKey K i = s)

theorem mem_coreBlock {K : V → Finset V} {s : Finset V} {i : V} :
    i ∈ coreBlock K s ↔ coreBlockKey K i = s := by
  classical
  simp [coreBlock]

/-- Exact contents of a singleton-keyed block, including its root. -/
theorem coreBlock_rooted (C : Finset (Finset V))
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    (r : V) (hr : K r = {r}) :
    coreBlock K {r} = insert r (univ.filter (fun i => i ≠ r ∧ K i = {i,r})) := by
  classical
  ext i
  simp only [mem_coreBlock,mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · intro eq
    rcases small_core_block_shape C K core up sym3 i with h | ⟨j,ne,h,hs⟩ | ⟨two,sameCore⟩
    · left
      have e := (coreBlockKey_single K h).symm.trans eq
      simpa using e
    · have e := (coreBlockKey_root K ne h hs).symm.trans eq
      have jr : j = r := by simpa using e
      subst j
      exact Or.inr ⟨ne,h⟩
    · rw [coreBlockKey_mutual K two sameCore] at eq
      rw [eq,card_singleton] at two
      omega
  · rintro (rfl | ⟨ne,hi⟩)
    · exact coreBlockKey_single K hr
    · exact coreBlockKey_root K ne hi hr

/-- A mutual core is exactly its own key fiber. -/
theorem coreBlock_mutual (C : Finset (Finset V))
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    (a : V) (two : 2 ≤ (K a).card) (sameCore : ∀ j ∈ K a, K j = K a) :
    coreBlock K (K a) = K a := by
  classical
  ext i
  rw [mem_coreBlock]
  constructor
  · intro eq
    rcases small_core_block_shape C K core up sym3 i with h | ⟨r,ne,h,hs⟩ | ⟨ti,mu⟩
    · have e := (coreBlockKey_single K h).symm.trans eq
      rw [← e,card_singleton] at two
      omega
    · have e := (coreBlockKey_root K ne h hs).symm.trans eq
      rw [← e,card_singleton] at two
      omega
    · rw [coreBlockKey_mutual K ti mu] at eq
      exact eq ▸ (core i).2.1
  · intro hi
    have e := sameCore i hi
    have ti : 2 ≤ (K i).card := by simpa only [e] using two
    have mu : ∀ j ∈ K i, K j = K i := by simpa only [e] using sameCore
    exact (coreBlockKey_mutual K ti mu).trans e

noncomputable def coreBlockKeys (K : V → Finset V) : Finset (Finset V) := by
  classical
  exact univ.image (coreBlockKey K)

/-- Different keys describe disjoint blocks. -/
theorem coreBlock_disjoint (K : V → Finset V) {s t : Finset V} (ne : s ≠ t) :
    Disjoint (coreBlock K s) (coreBlock K t) := by
  rw [Finset.disjoint_left]
  intro i si ti
  exact ne ((mem_coreBlock.mp si).symm.trans (mem_coreBlock.mp ti))

/-- The key fibers cover every coordinate. -/
theorem coreBlock_cover (K : V → Finset V) :
    (coreBlockKeys K).biUnion (coreBlock K) = univ := by
  ext i
  simp only [mem_biUnion,mem_univ,iff_true]
  exact ⟨coreBlockKey K i, mem_image.mpr ⟨i,mem_univ _,rfl⟩,mem_coreBlock.mpr rfl⟩

/-- Individual blocks in the partition have precisely the structures
used by the profile checker: a singleton root with at most two
dependents, or a mutual block of size two or three. -/
theorem coreBlock_profile (C : Finset (Finset V))
    (K : V → Finset V) (core : ∀ i, IsCore C i (K i))
    (up : ∀ i, (K i).card ≤ 3)
    (sym3 : ∀ i j, (K i).card = 3 → j ∈ K i → K j = K i)
    (cap : ∀ r, K r = {r} → (univ.filter (fun i => i ≠ r ∧ K i = {i,r})).card ≤ 2)
    (s : Finset V) (hs : s ∈ coreBlockKeys K) :
    (∃ r ∈ coreBlock K s, K r = {r} ∧ (coreBlock K s).card ≤ 3 ∧
      ∀ i ∈ (coreBlock K s).erase r, K i = {i,r}) ∨
    (2 ≤ (coreBlock K s).card ∧ (coreBlock K s).card ≤ 3 ∧
      ∀ i ∈ coreBlock K s, K i = coreBlock K s) := by
  classical
  have rooted (r : V) (hr : K r = {r}) (eq : s = {r}) :
      ∃ r ∈ coreBlock K s, K r = {r} ∧ (coreBlock K s).card ≤ 3 ∧
        ∀ i ∈ (coreBlock K s).erase r, K i = {i,r} := by
    let D := (univ : Finset V).filter (fun i => i ≠ r ∧ K i = {i,r})
    have b : coreBlock K s = insert r D := eq ▸ coreBlock_rooted C K core up sym3 r hr
    have rd : r ∉ D := by simp [D]
    have hc := cap r hr
    refine ⟨r,by rw [b]; exact mem_insert_self _ _,hr,?_,?_⟩
    · rw [b,card_insert_of_not_mem rd]
      change D.card ≤ 2 at hc
      omega
    · intro i hi
      rw [b,erase_insert rd] at hi
      exact (mem_filter.mp hi).2.2
  obtain ⟨a,_,e⟩ := mem_image.mp hs
  rcases small_core_block_shape C K core up sym3 a with h | ⟨r,ne,h,hr⟩ | ⟨two,mu⟩
  · exact Or.inl (rooted a h (e.symm.trans (coreBlockKey_single K h)))
  · exact Or.inl (rooted r hr (e.symm.trans (coreBlockKey_root K ne h hr)))
  · right
    have ke := e.symm.trans (coreBlockKey_mutual K two mu)
    rw [ke,coreBlock_mutual C K core up sym3 a two mu]
    exact ⟨two,up a,mu⟩

#print axioms coreBlock_profile
#print axioms coreBlock_cover
#print axioms small_core_block_shape
#print axioms coreBlock_rooted
#print axioms coreBlock_mutual
end UnionClosedBoundary
