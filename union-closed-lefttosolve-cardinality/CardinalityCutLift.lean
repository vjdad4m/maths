import CardinalityMissingUnionWitness

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A weighted union-closed result in a smaller dimension lifts through
a nonempty cut when the upper branch can pay for a monotone replacement
of every possible lower witness. -/
theorem cardinalityWeighted_cut_lift
    (F : Finset (Finset V)) (U C : Finset V) (htop : U ∈ F)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (cU : C ⊆ U) (cn : C.Nonempty)
    (small : ∀ G : Finset (Finset V), (∃ A ∈ G, A.Nonempty) →
      (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) → (G.biUnion id).card ≤ (U \ C).card →
        ∃ y : V, (∑ A ∈ G.filter (fun A => y ∉ A), (A.card+1)) ≤
          ∑ A ∈ G.filter (fun A => y ∈ A), A.card)
    (whole : ∀ A ∈ F, ¬Disjoint C A → C ⊆ A)
    (carry : ∀ x ∈ U \ C, ∃ y ∈ U, (∀ A ∈ F, x ∈ A → y ∈ A) ∧
      0 ≤ score (F.filter (fun A => ¬Disjoint C A)) y) :
    ∃ y : V, (∑ A ∈ F.filter (fun A => y ∉ A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => y ∈ A), A.card := by
  classical
  let L := F.filter (fun A => Disjoint C A)
  let H := F.filter (fun A => ¬Disjoint C A)
  have gl (A : Finset V) (hA : A ∈ L) : A ⊆ U \ C := by
    obtain ⟨af,d⟩ := mem_filter.mp hA
    intro y yA
    exact mem_sdiff.mpr ⟨hsub _ af yA,fun yc => Finset.disjoint_left.mp d yc yA⟩
  have unionClosed (A : Finset V) (a : A ∈ L) (B : Finset V) (b : B ∈ L) : A ∪ B ∈ L := by
    obtain ⟨aF,ad⟩ := mem_filter.mp a
    obtain ⟨bF,bd⟩ := mem_filter.mp b
    refine mem_filter.mpr ⟨hu _ aF _ bF,?_⟩
    exact Finset.disjoint_union_right.mpr ⟨ad,bd⟩
  have scoreSplit (x : V) : score L x + score H x = score F x :=
    sum_filter_add_sum_filter_not F (fun A => Disjoint C A) (contribution x)
  by_cases ne : ∃ A ∈ L, A.Nonempty
  · have cap := card_le_card (show L.biUnion id ⊆ U \ C from biUnion_subset.mpr (fun A hA => gl A hA))
    obtain ⟨x,wx⟩ := small L ne unionClosed cap
    have xUC : x ∈ U \ C := by
      by_contra! hx
      have hneg : L.filter (fun A => x ∉ A) = L := filter_eq_self.mpr (fun A ha he => hx (gl _ ha he))
      have hpos : L.filter (fun A => x ∈ A) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A m
        exact hx (gl _ (mem_filter.mp m).1 (mem_filter.mp m).2)
      rw [hneg,hpos,sum_empty] at wx
      obtain ⟨A,hA,_⟩ := ne
      have nz : 0 < ∑ B ∈ L, (B.card+1) :=
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨A,hA,by omega⟩
      omega
    obtain ⟨y,_,mono,hi⟩ := carry x xUC
    change 0 ≤ score H y at hi
    have same := score_mono_of_prerequisite L y x (fun A hA => mono _ (mem_filter.mp hA).1)
    have low := (score_nonneg_iff L x).mpr wx
    exact ⟨y,(score_nonneg_iff F y).mp (scoreSplit y ▸ (by omega))⟩
  obtain ⟨x,xc⟩ := cn
  have xU := cU xc
  have uh : U ∈ H := mem_filter.mpr ⟨htop,fun d => Finset.disjoint_left.mp d xc xU⟩
  have hi : 1 ≤ score H x := by
    unfold score
    rw [← sum_erase_add _ _ uh]
    have nonneg : 0 ≤ ∑ A ∈ H.erase U, contribution x A := by
      apply sum_nonneg
      intro A hA
      obtain ⟨aF,he⟩ := mem_filter.mp (mem_erase.mp hA).2
      simp [contribution,whole A aF he xc]
    have e : contribution x U = (U.card:ℤ) := by simp [contribution,xU]
    have one := card_pos.mpr (show U.Nonempty from ⟨x,xU⟩)
    omega
  have lower : (-1 : ℤ) ≤ score L x := by
    have only : ∀ A ∈ L, A = ∅ := fun A a => not_nonempty_iff_eq_empty.mp (fun n => ne ⟨A,a,n⟩)
    by_cases e : (∅ : Finset V) ∈ L
    · have h : L = {∅} := by
        ext A
        rw [mem_singleton]
        exact ⟨only A,fun eq => eq.symm ▸ e⟩
      simp [h,score,contribution]
    · have h : L = ∅ := eq_empty_iff_forall_notMem.mpr (fun A a => e (only A a ▸ a))
      simp [h,score]
  refine ⟨x,(score_nonneg_iff F x).mp ?_⟩
  rw [← scoreSplit]
  omega

#print axioms cardinalityWeighted_cut_lift
end UnionClosedBoundary
