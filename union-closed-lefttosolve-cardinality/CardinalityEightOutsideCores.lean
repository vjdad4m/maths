import CardinalityEightSevenThreshold

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- In an intersection-closed family of sets of sizes three through five
(allowing the empty set), two overlaps through a common member force an overlap. -/
theorem finite_overlap_trans
    {A B C : Finset V}
    (hB : B.card ≤ 5)
    (hAB : 3 ≤ (A ∩ B).card)
    (hBC : 3 ≤ (B ∩ C).card) :
    (A ∩ C).Nonempty := by
  by_contra hn
  have hd : Disjoint (A ∩ B) (B ∩ C) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hn ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).2⟩⟩
  have hb : (A ∩ B) ∪ (B ∩ C) ⊆ B := union_subset
    (fun _ hx => (mem_inter.mp hx).2) (fun _ hx => (mem_inter.mp hx).1)
  have hc := card_le_card hb
  rw [card_union_of_disjoint hd] at hc
  omega

/-- For an eight-point family with unique seven-set and no six-set,
proper members containing the point omitted by the seven-set have
complements forming an intersection-closed family (with empty set)
on at most seven points, all nonempty sets having size between three and five. -/
theorem outsideComplementStructure
    (F : Finset (Finset V)) (U : Finset V) (x : V)
    (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h6 : ∀ A ∈ F, A.card ≠ 6)
    (h7 : ∀ A ∈ F, A.card = 7 → x ∉ A) :
    let D := (F.filter (fun A => x ∈ A)).image (fun A => U \ A)
    (∀ A ∈ D, A ⊆ U.erase x ∧ A.card ≤ 5 ∧ (A.Nonempty → 3 ≤ A.card)) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D) := by
  classical
  dsimp only
  constructor
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨ha,hx⟩ := mem_filter.mp hA
    have hc := card_sdiff_of_subset (hsub A ha)
    rw [hU] at hc
    have hsmall := hshort A ha ⟨x,hx⟩
    refine ⟨?_,by omega,?_⟩
    · intro y hy
      obtain ⟨hyU,hyA⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun h => hyA (h ▸ hx),hyU⟩
    · intro hn
      have hp := card_pos.mpr hn
      have hno6 := h6 A ha
      have hno7 : A.card ≠ 7 := fun he => h7 A ha he hx
      omega
  · intro A hA B hB
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hB
    obtain ⟨hc,hcx⟩ := mem_filter.mp hC
    obtain ⟨he,_⟩ := mem_filter.mp hE
    apply mem_image.mpr
    refine ⟨C ∪ E,mem_filter.mpr ⟨hu C hc E he,mem_union_left _ hcx⟩,?_⟩
    ext y
    simp only [mem_sdiff,mem_inter,mem_union]
    tauto

/-- Any pairwise overlapping, nonempty group in the complement family
has a common core with at least three points. -/
theorem finite_overlap_common_core (D S : Finset (Finset V))
    (hS : S ⊆ D) (hSn : S.Nonempty)
    (hD : ∀ A ∈ D, A.card ≤ 5 ∧ (A.Nonempty → 3 ≤ A.card))
    (hclose : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D)
    (hn : ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty) :
    ∃ K ∈ D, 3 ≤ K.card ∧ ∀ A ∈ S, K ⊆ A := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hSn).elim
  | @insert A S hAS ih =>
    have ha : A ∈ D := hS (mem_insert_self A S)
    have hnA : A.Nonempty := by
      simpa using hn A (mem_insert_self A S) A (mem_insert_self A S)
    by_cases hE : S.Nonempty
    · have hsd : S ⊆ D := fun B hb => hS (mem_insert_of_mem hb)
      have hno : ∀ B ∈ S, ∀ C ∈ S, (B ∩ C).Nonempty :=
        fun B hb C hc => hn B (mem_insert_of_mem hb) C (mem_insert_of_mem hc)
      obtain ⟨K,hKD,hK3,hKS⟩ := ih hsd hE hno
      obtain ⟨B,hB⟩ := hE
      have hkB := hKS B hB
      have hab := hn B (mem_insert_of_mem hB) A (mem_insert_self A S)
      have hbA := (hD _ (hclose B (hsd hB) A ha)).2 hab
      have hnon : (K ∩ A).Nonempty :=
        finite_overlap_trans (hD _ (hsd hB)).1 (by rwa [inter_eq_left.mpr hkB]) hbA
      have hmem := hclose K hKD A ha
      refine ⟨K ∩ A,hmem,(hD _ hmem).2 hnon,?_⟩
      intro C hc
      rcases mem_insert.mp hc with rfl|hc
      · exact inter_subset_right
      · exact inter_subset_left.trans (hKS C hc)
    · have hEmpty := not_nonempty_iff_eq_empty.mp hE
      subst S
      exact ⟨A,ha,(hD A ha).2 hnA,fun B hb => by
        obtain rfl := mem_singleton.mp hb
        exact Subset.rfl⟩

#print axioms outsideComplementStructure
#print axioms finite_overlap_common_core
end UnionClosedBoundary
