import CardinalityEightSevenTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If neither five-sets nor six-sets occur, distinct four-sets consume
disjoint pairs of points. This limits the four-layer to four members
and forces the triple layer into the already proved seven-triple range. -/
theorem cardinalityWeighted_eight_no_five_or_six
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hn5 : ∀ A ∈ F, A.card ≠ 5)
    (hn6 : ∀ A ∈ F, A.card ≠ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  apply cardinalityWeighted_eight_at_most_seven_triples F U htop hU hsub hu hshort
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
  change T.card ≤ 7
  have tf (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hd : (↑D : Set (Finset V)).PairwiseDisjoint (fun X => X.powersetCard 2) := by
    intro A ha B hb hne
    obtain ⟨haF,ha4⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hbF,hb4⟩ := mem_filter.mp (mem_coe.mp hb)
    apply disjoint_left.mpr
    intro C hca hcb
    have h2 := (mem_powersetCard.mp hca).2
    have hI := card_le_card (subset_inter (mem_powersetCard.mp hca).1 (mem_powersetCard.mp hcb).1)
    have hJ := card_union_add_card_inter A B
    have hL := card_union_gt_of_same_card A B (ha4.trans hb4.symm) hne
    have hf := hu A haF B hbF
    have no5 := hn5 _ hf
    have no6 := hn6 _ hf
    omega
  have hD : D.card ≤ 4 := by
    have eq : (D.biUnion (fun X => X.powersetCard 2)).card = D.card*6 := by
      rw [card_biUnion hd]
      have hcard : ∀ A ∈ D, (A.powersetCard 2).card = 6 := fun A ha => by
        rw [card_powersetCard,(mem_filter.mp ha).2]
        decide
      rw [sum_congr rfl hcard]
      simp
    have hle : (D.biUnion (fun X => X.powersetCard 2)).card ≤ (U.powersetCard 2).card := by
      apply card_le_card
      intro C hc
      obtain ⟨A,ha,hcA⟩ := mem_biUnion.mp hc
      exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hcA).1.trans (hsub A (mem_filter.mp ha).1),
        (mem_powersetCard.mp hcA).2⟩
    rw [eq,card_powersetCard,hU] at hle
    norm_num [Nat.choose] at hle
    omega
  let P := mixedPairs T T
  have hl := mixedPairs_lower T T U 3 3 tf tf
  rw [hU] at hl
  norm_num [Nat.choose] at hl
  change T.card*T.card ≤ P.card+T.card at hl
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  have props (p : Finset V × Finset V) (hp : p ∈ P) : p.1 ∪ p.2 ∈ D := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    have hc1 := (tf _ h1).2
    have hc2 := (tf _ h2).2
    have hf := hu _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1
    have hl := card_union_gt_of_same_card p.1 p.2 (hc1.trans hc2.symm)
      (fun eq => hn (eq ▸ Subset.rfl))
    have hj := card_union_add_card_inter p.1 p.2
    have no5 := hn5 _ hf
    have no6 := hn6 _ hf
    exact mem_filter.mpr ⟨hf,by omega⟩
  have upper (A : Finset V) (ha : A ∈ D) : cnt A ≤ 12 := by
    have hsub' : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
        (properPairs T U).filter (fun p => p.1 ∪ p.2 = A) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hm,hn⟩ := mem_filter.mp hp
      have h4 := (mem_filter.mp (props p hp)).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun eq => hn (eq ▸ Subset.rfl),?_⟩,he⟩
      intro eq
      rw [eq,hU] at h4
      omega
    have hf := properPairs_fiber_le T U A 3 (fun X hx => (tf X hx).2)
    rw [(mem_filter.mp ha).2] at hf
    exact (card_le_card hsub').trans (hf.trans (by decide))
  have hc : P.card = ∑ A ∈ D, cnt A := card_eq_sum_card_fiberwise props
  have hP : P.card ≤ 48 := by
    rw [hc]
    calc
      _ ≤ ∑ _ ∈ D, 12 := sum_le_sum upper
      _ = D.card*12 := by simp
      _ ≤ 48 := by omega
  by_contra h8
  have t8 : 8 ≤ T.card := by omega
  have hmul := Nat.mul_le_mul t8 t8
  have strong : T.card*8 ≤ T.card*T.card := Nat.mul_le_mul_left _ t8
  omega

#print axioms cardinalityWeighted_eight_no_five_or_six
end UnionClosedBoundary
