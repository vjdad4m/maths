import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem singleton_generated (Q : Finset (Finset V))
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (S : Finset V) (hn : S.Nonempty) (hs : ∀ v ∈ S, ({v} : Finset V) ∈ Q) : S ∈ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert v S hv ih =>
    have hh : ({v} : Finset V) ∈ Q := hs _ (mem_insert_self _ _)
    by_cases he : S = ∅
    · simpa [he] using hh
    · have hS := ih (nonempty_iff_ne_empty.mpr he)
          (fun y hy => hs _ (mem_insert_of_mem hy))
      simpa only [singleton_union] using hu _ hh _ hS

/-- The optional small sets in the shadow of the two twin points have
limited ranks. A four-set is forbidden, and the unique possible five-set
omits the distinguished coordinate. -/
theorem twin_shadow_rank_caps (Q : Finset (Finset V)) (D : Finset V) (x : V)
    (hD : D.card = 6) (hx : x ∈ D)
    (hsub : ∀ A ∈ Q, A ⊆ D)
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (h4 : ∀ A ∈ Q, A.card ≠ 4)
    (h5x : ∀ A ∈ Q, x ∈ A → A.card ≠ 5) :
    (Q.filter (fun A => A.card = 1)).card ≤ 3 ∧
    (Q.filter (fun A => A.card = 2)).card ≤ 3 ∧
    (Q.filter (fun A => A.card = 3)).card ≤ 3 ∧
    ((Q.filter (fun A => A.card = 1)).card = 3 →
      (Q.filter (fun A => A.card = 3)).card ≤ 1) := by
  classical
  let E := D.filter (fun v => ({v} : Finset V) ∈ Q)
  let S := Q.filter (fun A => A.card = 1)
  let P := Q.filter (fun A => A.card = 2)
  let T := Q.filter (fun A => A.card = 3)
  have hE : E.image (fun v => ({v} : Finset V)) = S := by
    ext A
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2,card_singleton _⟩
    · intro h
      obtain ⟨ha,h1⟩ := mem_filter.mp h
      obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hsub _ ha (mem_singleton_self _),ha⟩,rfl⟩
  have hES : S.card = E.card := by
    rw [← hE,card_image_of_injective _]
    intro u v h
    simpa using h
  have hS : S.card ≤ 3 := by
    rw [hES]
    by_contra! h
    obtain ⟨A,hAE,hAc⟩ := exists_subset_card_eq (show 4 ≤ E.card by omega)
    have hAQ := singleton_generated Q hu A (card_pos.mp (by omega))
      (fun v hv => (mem_filter.mp (hAE hv)).2)
    exact h4 A hAQ hAc
  have hP : P.card ≤ 3 := by
    by_contra! hlarge
    obtain ⟨A,hAp,B,hBp,hAB⟩ := one_lt_card.mp (show 1 < P.card by omega)
    obtain ⟨ha,ha2⟩ := mem_filter.mp hAp
    obtain ⟨hb,hb2⟩ := mem_filter.mp hBp
    have hab4 := h4 _ (hu A ha B hb)
    have habL := card_lt_card (show A ⊂ A ∪ B from ssubset_of_subset_of_ne subset_union_left
      (fun e => hAB ((eq_of_subset_of_card_le (show B ⊆ A from e ▸ subset_union_right) (by omega)).symm)))
    have habU := card_union_le A B
    have h3 : (A ∪ B).card = 3 := by omega
    have all : P ⊆ (A ∪ B).powersetCard 2 := by
      intro C hCp
      obtain ⟨hc,hc2⟩ := mem_filter.mp hCp
      refine mem_powersetCard.mpr ⟨?_,hc2⟩
      have hin := card_union_add_card_inter A C
      have hneq := h4 _ (hu A ha C hc)
      have hACl := card_union_le A C
      have hI : 1 ≤ (A ∩ C).card := by omega
      have hI' := card_le_card (show A ∩ C ⊆ (A ∪ B) ∩ C from inter_subset_inter subset_union_left (Subset.rfl : C ⊆ C))
      have hCU := card_union_add_card_inter (A ∪ B) C
      have hno := h4 _ (hu _ (hu A ha B hb) C hc)
      have hCU3 : ((A ∪ B) ∪ C).card ≤ 3 := by omega
      have he : (A ∪ B) = (A ∪ B) ∪ C := eq_of_subset_of_card_le subset_union_left (by omega)
      exact he ▸ subset_union_right
    have hn := card_le_card all
    rw [card_powersetCard,h3] at hn
    change P.card ≤ 3 at hn
    omega
  have triples_pair (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card ≠ 4 ∧ 3 < (A ∪ B).card := by
    obtain ⟨ha',ha3⟩ := mem_filter.mp ha
    obtain ⟨hb',hb3⟩ := mem_filter.mp hb
    have hin : A ⊂ A ∪ B := ssubset_of_subset_of_ne subset_union_left
      (fun e => hne (eq_of_subset_of_card_le (show B ⊆ A from e ▸ subset_union_right) (by omega)).symm)
    exact ⟨h4 _ (hu A ha' B hb'),by have h := card_lt_card hin; omega⟩
  let J := D.erase x
  let Tx := T.filter (fun A => x ∈ A)
  let Tn := T.filter (fun A => x ∉ A)
  have hJ : J.card = 5 := by rw [card_erase_of_mem hx,hD]
  have tn_sub (A : Finset V) (ha : A ∈ Tn) : A ⊆ J := by
    intro a h
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp ha).2 (e ▸ h),
      hsub A (mem_filter.mp (mem_filter.mp ha).1).1 h⟩
  have hTx : Tx.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    by_contra hne
    obtain ⟨ha,ax⟩ := mem_filter.mp ha
    obtain ⟨hb,bx⟩ := mem_filter.mp hb
    have hh := triples_pair A B ha hb hne
    obtain ⟨ha,ha3⟩ := mem_filter.mp ha
    obtain ⟨hb,hb3⟩ := mem_filter.mp hb
    have hc := card_union_add_card_inter A B
    have hI : 1 ≤ (A ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨ax,bx⟩⟩
    have hNo := h5x _ (hu A ha B hb) (mem_union_left _ ax)
    omega
  have tn_union (A B : Finset V) (ha : A ∈ Tn) (hb : B ∈ Tn) (hne : A ≠ B) :
      A ∪ B = J ∧ (A ∩ B).card = 1 := by
    have hh := triples_pair A B (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne
    have hs := union_subset (tn_sub A ha) (tn_sub B hb)
    have hc := card_le_card hs
    have hAc := (mem_filter.mp (mem_filter.mp ha).1).2
    have hBc := (mem_filter.mp (mem_filter.mp hb).1).2
    have hI := card_union_add_card_inter A B
    exact ⟨eq_of_subset_of_card_le hs (by omega),by omega⟩
  have hTn : Tn.card ≤ 2 := by
    by_contra! hh
    obtain ⟨A,ha,B,hb,hab⟩ := one_lt_card.mp (show 1 < Tn.card by omega)
    have c2 : ({A,B} : Finset (Finset V)).card = 2 := by simp [hab]
    let O := Tn \ {A,B}
    have hsub2 : ({A,B} : Finset (Finset V)) ⊆ Tn := by simp [insert_subset_iff,ha,hb]
    have hO : O.card = Tn.card - 2 := by rw [card_sdiff_of_subset hsub2,c2]
    obtain ⟨C,hC⟩ := card_pos.mp (show 0 < O.card by omega)
    obtain ⟨hc,hcnot⟩ := mem_sdiff.mp hC
    have hca : C ≠ A := fun e => hcnot (by simp [e])
    have hcb : C ≠ B := fun e => hcnot (by simp [e])
    have hAC := (tn_union C A hc ha hca).2
    have hBC := (tn_union C B hc hb hcb).2
    have hAB := (tn_union A B ha hb hab).1
    have hCsub : C ⊆ (C ∩ A) ∪ (C ∩ B) := by
      intro a h
      have hh := mem_union.mp (hAB.symm ▸ tn_sub C hc h)
      exact hh.elim (fun ha => mem_union_left _ (mem_inter.mpr ⟨h,ha⟩))
        (fun hb => mem_union_right _ (mem_inter.mpr ⟨h,hb⟩))
    have hC3 := (mem_filter.mp (mem_filter.mp hc).1).2
    have hl := (card_le_card hCsub).trans (card_union_le _ _)
    omega
  have ht : T.card ≤ 3 := by
    have h := card_filter_add_card_filter_not (s := T) (fun A => x ∈ A)
    change Tx.card + Tn.card = T.card at h
    omega
  refine ⟨hS,hP,ht,?_⟩
  intro hs3
  have hE3 : E.card = 3 := hES.symm.trans hs3
  have every (A : Finset V) (ha : A ∈ T) : A = E := by
    obtain ⟨ha,ha3⟩ := mem_filter.mp ha
    apply eq_of_subset_of_card_le
    · intro y hy
      by_contra hye
      have heA : ¬ E ⊆ A := fun h =>
        hye ((eq_of_subset_of_card_le h (by omega : A.card ≤ E.card)) ▸ hy)
      obtain ⟨z,hz,hzA⟩ := not_subset.mp heA
      have hzQ := (mem_filter.mp hz).2
      have hQ := hu _ hzQ _ ha
      rw [singleton_union] at hQ
      exact h4 _ hQ (by rw [card_insert_of_notMem hzA,ha3])
    · omega
  exact card_le_one.mpr (fun A ha B hb => (every A ha).trans (every B hb).symm)

#print axioms twin_shadow_rank_caps
end UnionClosedBoundary
