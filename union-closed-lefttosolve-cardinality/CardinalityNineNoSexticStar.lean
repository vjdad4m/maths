import CardinalityNineNoSexticCounts
import CardinalityNineNoSexticTripleCore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 8000 in
/-- When there is no six-set and the triples have a common point with
at least twenty triples, every quartic and pentic contains the same
point. Otherwise their prohibited six-set unions would omit too many
edges from the link of that point. -/
theorem nine_large_triple_star_contains_quartics_pentics
    (F : Finset (Finset V)) (U : Finset V) (x : V) (hU : U.card = 9) (xu : x ∈ U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noS : ∀ A ∈ F, A.card ≠ 6)
    (star : ∀ A ∈ F, A.card = 3 → x ∈ A)
    (many : 20 ≤ (F.filter (fun A => A.card = 3)).card)
    (B : Finset V) (hB : B ∈ F) (r : B.card = 4 ∨ B.card = 5) : x ∈ B := by
  classical
  by_contra! xb
  let W := U.erase x
  let T := F.filter (fun A => A.card = 3)
  let P := T.image (fun A => A.erase x)
  have w8 : W.card = 8 := by rw [card_erase_of_mem xu,hU]
  have bW : B ⊆ W := fun u ub => mem_erase.mpr ⟨fun e => xb (e ▸ ub),hsub _ hB ub⟩
  have pc : P.card = T.card := by
    apply card_image_of_injOn
    intro A ha C hc eq
    obtain ⟨hA,a3⟩ := mem_filter.mp ha
    obtain ⟨hC,c3⟩ := mem_filter.mp hc
    have e : A.erase x = C.erase x := eq
    have isA := insert_erase (star _ hA a3)
    rw [e,insert_erase (star _ hC c3)] at isA
    exact isA.symm
  have p20 : 20 ≤ P.card := by rwa [pc]
  have ends (A : Finset V) (hA : A ∈ T) :
      A.erase x ⊆ W ∧ (A.erase x).card = 2 := by
    obtain ⟨aF,a3⟩ := mem_filter.mp hA
    exact ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,hsub _ aF (mem_erase.mp hy).2⟩,
      by rw [card_erase_of_mem (star _ aF a3),a3]⟩
  have intEq (A : Finset V) : A.erase x ∩ B = A ∩ B := by
    ext y
    simp only [mem_inter,mem_erase]
    constructor
    · rintro ⟨⟨_,hA⟩,hB⟩
      exact ⟨hA,hB⟩
    · rintro ⟨hA,hB⟩
      exact ⟨⟨fun e => xb (e ▸ hB),hA⟩,hB⟩
  rcases r with b4|b5
  · have sep : P ⊆ B.powersetCard 2 ∪ (W \ B).powersetCard 2 := by
      intro A hA
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
      obtain ⟨cF,c3⟩ := mem_filter.mp hC
      obtain ⟨cu,c2⟩ := ends _ hC
      have fin := card_le_card (inter_subset_left : C.erase x ∩ B ⊆ C.erase x)
      have n1 : (C.erase x ∩ B).card ≠ 1 := by
        rw [intEq]
        intro q
        have b := card_union_add_card_inter C B
        exact noS _ (hu _ cF _ hB) (by omega)
      rcases (show (C.erase x ∩ B).card = 0 ∨ (C.erase x ∩ B).card = 2 by omega) with h|h
      · have co : C.erase x ⊆ W \ B := by
          intro y hy
          refine mem_sdiff.mpr ⟨cu hy,?_⟩
          intro hb
          have m : y ∈ C.erase x ∩ B := mem_inter.mpr ⟨hy,hb⟩
          rw [card_eq_zero.mp h] at m
          exact notMem_empty _ m
        exact mem_union_right _ (mem_powersetCard.mpr ⟨co,c2⟩)
      · have e : C.erase x ∩ B = C.erase x :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        exact mem_union_left _ (mem_powersetCard.mpr ⟨e ▸ inter_subset_right,c2⟩)
    have h := (card_le_card sep).trans (card_union_le _ _)
    rw [card_powersetCard,card_powersetCard,b4,card_sdiff_of_subset bW,w8,b4] at h
    change P.card ≤ 12 at h
    omega
  · have s : P ⊆ W.powersetCard 2 \ B.powersetCard 2 := by
      intro A hA
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
      obtain ⟨cF,c3⟩ := mem_filter.mp hC
      obtain ⟨cu,c2⟩ := ends _ hC
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨cu,c2⟩,?_⟩
      intro hh
      have cc := (mem_powersetCard.mp hh).1
      have d : (C.erase x ∩ B).card = 2 := by rw [inter_eq_left.mpr cc,c2]
      rw [intEq] at d
      have n := card_union_add_card_inter C B
      exact noS _ (hu _ cF _ hB) (by omega)
    have bs : B.powersetCard 2 ⊆ W.powersetCard 2 := by
      intro D hD
      obtain ⟨dd,s⟩ := mem_powersetCard.mp hD
      exact mem_powersetCard.mpr ⟨dd.trans bW,s⟩
    have q := card_le_card s
    rw [card_sdiff_of_subset bs,card_powersetCard,card_powersetCard,w8,b5] at q
    change P.card ≤ 18 at q
    omega

set_option maxRecDepth 8000 in
/-- Even with arbitrary seven-sets, the link of a large triple star
gives a nonnegative score in the nine-point, no-six-set region. -/
theorem cardinalityWeighted_nine_no_six_many_triples
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noS : ∀ A ∈ F, A.card ≠ 6)
    (many : 20 ≤ (F.filter (fun A => A.card = 3)).card)
    (ho : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  have hi (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) : (A ∩ B).Nonempty := by
    obtain ⟨af,a3⟩ := mem_filter.mp ha
    obtain ⟨bf,b3⟩ := mem_filter.mp hb
    apply card_pos.mp
    by_contra! h
    have n := card_union_add_card_inter A B
    exact noS _ (hu _ af _ bf) (by omega)
  obtain ⟨x,hx⟩ := intersecting_triples_nine_twenty_common U T hU (fun A ha => (mem_filter.mp ha).2)
    (fun A ha => hsub _ (mem_filter.mp ha).1) hi many
  have star (A : Finset V) (ha : A ∈ F) (a3 : A.card = 3) : x ∈ A :=
    hx A (mem_filter.mpr ⟨ha,a3⟩)
  have xu : x ∈ U := by
    have t : 0 < T.card := (by change 20 ≤ T.card at many; omega)
    obtain ⟨A,hA⟩ := card_pos.mp t
    exact hsub _ (mem_filter.mp hA).1 (hx _ hA)
  have large (A : Finset V) (hA : A ∈ F) (r : A.card = 4 ∨ A.card = 5) : x ∈ A :=
    nine_large_triple_star_contains_quartics_pentics F U x hU xu hsub hu noS star many A hA r
  let W := U.erase x
  have w8 : W.card = 8 := by rw [card_erase_of_mem xu,hU]
  let Bad7 := F.filter (fun A => A.card = 7 ∧ x ∉ A)
  let Bad8 := F.filter (fun A => A.card = 8 ∧ x ∉ A)
  let Good8 := F.filter (fun A => A.card = 8 ∧ x ∈ A)
  let Empty := F.filter (fun A => A.card = 0)
  have wSub (A : Finset V) (ha : A ∈ F) (hx : x ∉ A) : A ⊆ W := by
    intro y hy
    exact mem_erase.mpr ⟨fun q => hx (q ▸ hy),hsub _ ha hy⟩
  have b7 : Bad7.card ≤ 8 := by
    have e : Bad7 ⊆ W.powersetCard 7 := fun A hA => by
      obtain ⟨ha,ar,ax⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨wSub _ ha ax,ar⟩
    have b := card_le_card e
    rw [card_powersetCard,w8] at b
    exact b
  have b8 : Bad8.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    have obj (C : Finset V) (hC : C ∈ Bad8) : C = W := by
      obtain ⟨hf,hr,hx⟩ := mem_filter.mp hC
      exact eq_of_subset_of_card_le (wSub _ hf hx) (by omega)
    exact (obj _ hA).trans (obj _ hB).symm
  have eb : Empty.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    exact (card_eq_zero.mp (mem_filter.mp hA).2).trans ((card_eq_zero.mp (mem_filter.mp hB).2).symm)
  have split8 : Good8.card+Bad8.card = (F.filter (fun A => A.card = 8)).card := by
    simpa only [Good8,Bad8,filter_filter] using
      (card_filter_add_card_filter_not (s := F.filter (fun A => A.card = 8)) (fun A => x ∈ A))
  have each (A : Finset V) (ha : A ∈ F) :
      (if A.card = 3 then (3:ℤ) else 0) + (if A = U then 9 else 0) +
      (if A.card = 8 ∧ x ∈ A then 8 else 0) - (if A.card = 0 then 1 else 0) -
      (if A.card = 7 ∧ x ∉ A then 8 else 0) - (if A.card = 8 ∧ x ∉ A then 9 else 0) ≤
      contribution x A := by
    by_cases e : A = U
    · subst A
      simp [hU,xu,contribution]
    have cap := card_le_card (hsub _ ha)
    rw [hU] at cap
    have n9 : A.card ≠ 9 := fun r => e (eq_of_subset_of_card_le (hsub _ ha) (by omega))
    have n6 := noS _ ha
    have sa : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases n : A.Nonempty
      · exact Or.inr (hmin _ ha n)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp n))
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 7 ∨ A.card = 8 by omega)
       with h0|h3|h4|h5|h7|h8
    · have a := card_eq_zero.mp h0
      simpa [a,contribution] using (show (if A = U then (9:ℤ) else 0) ≤ 0 by simp [e])
    · simp [h3,e,contribution,star _ ha h3]
    · simp [h4,e,contribution,large _ ha (Or.inl h4)]
    · simp [h5,e,contribution,large _ ha (Or.inr h5)]
    · by_cases a : x ∈ A <;> simp [h7,e,contribution,a]
    · by_cases a : x ∈ A <;> simp [h8,e,contribution,a]
  have hUone : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    intro eq
    exact eq.symm ▸ htop
  have tot := sum_le_sum each
  simp only [sum_sub_distrib,sum_add_distrib,← sum_filter,hUone,sum_const,nsmul_eq_mul,
    card_singleton,Int.ofNat_one,one_mul] at tot
  simp only [mul_one] at tot
  change (T.card : ℤ)*3+9+(Good8.card : ℤ)*8-Empty.card-(Bad7.card : ℤ)*8-
    (Bad8.card : ℤ)*9 ≤ score F x at tot
  refine ⟨x,(score_nonneg_iff F x).mp ?_⟩
  change 20 ≤ T.card at many
  omega

/-- Improved high-credit bound: either a large triple star already gives
a witness, or only nineteen triples and eleven quartics need paid for. -/
theorem cardinalityWeighted_nine_no_six_medium_credit
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noS : ∀ A ∈ F, A.card ≠ 6)
    (ho : 2 ≤ (F.filter (fun A => A.card = 8)).card)
    (high : 304 ≤ 33*(F.filter (fun A => A.card = 7)).card + 55*(F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  by_cases t : 20 ≤ (F.filter (fun A => A.card = 3)).card
  · exact cardinalityWeighted_nine_no_six_many_triples F U htop hU hsub hu hmin noS t ho
  have q := (nine_no_sextic_lower_rank_caps F U hU hsub hu noS).2
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  omega

#print axioms nine_large_triple_star_contains_quartics_pentics
#print axioms cardinalityWeighted_nine_no_six_many_triples
#print axioms cardinalityWeighted_nine_no_six_medium_credit
end UnionClosedBoundary
