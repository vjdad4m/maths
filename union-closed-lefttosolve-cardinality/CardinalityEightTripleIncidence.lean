import CardinalityEightSeventeenTriples
import CardinalitySixTwoIntersectingTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The number of ordered pairs of distinct triples is controlled by their
possible joins: a quartic gets at most 12, a quintic 30, a sextic 20. -/
theorem eight_triples_pair_budget (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let t := (F.filter (fun A => A.card = 3)).card
    t*(t-1) ≤ 12*(F.filter (fun A => A.card = 4)).card +
      30*(F.filter (fun A => A.card = 5)).card +
      20*(F.filter (fun A => A.card = 6)).card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let P := mixedPairs T T
  let num (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  have d (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have bound := mixedPairs_lower T T U 3 3 d d
  norm_num [hU,Nat.choose] at bound
  change T.card*T.card ≤ P.card + T.card at bound
  have form (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ 4 ≤ (p.1 ∪ p.2).card ∧ (p.1 ∪ p.2).card ≤ 6 := by
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have h1 := (d _ ha).2
    have h2 := (d _ hb).2
    have cb := card_union_le p.1 p.2
    refine ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,?_,by omega⟩
    by_contra! h
    have e : p.2 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (e ▸ subset_union_left)
  have per (A : Finset V) (_ : A ∈ F) :
      num A ≤ (if A.card = 4 then 12 else 0) +
        (if A.card = 5 then 30 else 0) + (if A.card = 6 then 20 else 0) := by
    by_cases j : 4 ≤ A.card ∧ A.card ≤ 6
    · let R := T.filter (fun X => X ⊆ A)
      have hr : R.card ≤ A.card.choose 3 := by
        have hs : R ⊆ A.powersetCard 3 := fun X hx =>
          mem_powersetCard.mpr ⟨(mem_filter.mp hx).2,(d _ (mem_filter.mp hx).1).2⟩
        simpa only [card_powersetCard] using card_le_card hs
      have sub : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
          (mixedPairs R R).filter (fun p => p.1 ∪ p.2 = A) := by
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        obtain ⟨ha,hb⟩ := mem_product.mp hm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨ha,he ▸ subset_union_left⟩,mem_filter.mpr ⟨hb,he ▸ subset_union_right⟩⟩,hn⟩,he⟩
      have c := (card_le_card sub).trans (mixedPairs_fiber_le R R A 3 3
        (fun X hx => (d X (mem_filter.mp hx).1).2)
        (fun X hx => (d X (mem_filter.mp hx).1).2))
      change num A ≤ R.card * (3 : ℕ).choose (6-A.card) at c
      rcases (show A.card = 4 ∨ A.card = 5 ∨ A.card = 6 by omega) with k|k|k <;>
        rw [k] at hr c ⊢ <;> norm_num [Nat.choose] at hr c ⊢ <;> omega
    · have z : num A = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hh,hA⟩ := mem_filter.mp hp
        obtain ⟨_,h1,h2⟩ := form p hh
        rw [hA] at h1 h2
        exact j ⟨h1,h2⟩
      omega
  have total : P.card = ∑ A ∈ F, num A := card_eq_sum_card_fiberwise
    (fun p hp => (form p hp).1)
  have h := sum_le_sum per
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  rw [← total] at h
  change T.card*(T.card-1) ≤ _
  by_cases ht : T.card = 0
  · simp [ht]
  · have tt : T.card*(T.card-1)+T.card = T.card*T.card := by
      rw [← Nat.mul_succ]
      have e : T.card-1+1 = T.card := by omega
      change T.card * (T.card-1+1) = _
      rw [e]
    have cut : T.card*(T.card-1) ≤ P.card := by omega
    exact cut.trans (by simpa only [Nat.cast_id,Nat.mul_comm] using h)

/-- Double-count incidences between the triples and all subsets of one rank.
Missing higher sets are charged separately from present ones. -/
private theorem triple_incidence (F : Finset (Finset V)) (U : Finset V) (r b δ : ℕ)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U) (hr : 3 ≤ r)
    (hbound : ∀ W ∈ U.powersetCard r,
      ((F.filter (fun A => A.card = 3)).filter (fun A => A ⊆ W)).card ≤
        b + (if W ∈ F then δ else 0)) :
    (F.filter (fun A => A.card = 3)).card * (5 : ℕ).choose (r-3) ≤
      (8 : ℕ).choose r * b + (F.filter (fun A => A.card = r)).card * δ := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let C := U.powersetCard r
  let I := (T ×ˢ C).filter (fun p => p.1 ⊆ p.2)
  have fibers (A : Finset V) (ha : A ∈ T) :
      (I.filter (fun p => p.1 = A)).card = (5 : ℕ).choose (r-3) := by
    have hA := (mem_filter.mp ha).2
    have hAU := hsub _ (mem_filter.mp ha).1
    let D := (U \ A).powersetCard (r-3)
    have hm : I.filter (fun p => p.1 = A) = D.image (fun R => (A,A ∪ R)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hm,hpa⟩ := mem_filter.mp hp
        obtain ⟨hm,hsub⟩ := mem_filter.mp hm
        obtain ⟨_,hC⟩ := mem_product.mp hm
        obtain ⟨hpU,hpr⟩ := mem_powersetCard.mp hC
        have ss : A ⊆ p.2 := hpa ▸ hsub
        refine mem_image.mpr ⟨p.2 \ A,mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hpU,?_⟩,?_⟩
        · rw [card_sdiff_of_subset ss,hA,hpr]
        · refine Prod.ext hpa.symm ?_
          rw [union_comm,sdiff_union_of_subset ss]
      · intro hp
        obtain ⟨R,hR,rfl⟩ := mem_image.mp hp
        obtain ⟨hRU,hRr⟩ := mem_powersetCard.mp hR
        have dis : Disjoint A R := disjoint_left.mpr (fun x hx hxR => (mem_sdiff.mp (hRU hxR)).2 hx)
        have fam : A ∪ R ∈ C := mem_powersetCard.mpr ⟨union_subset hAU (hRU.trans sdiff_subset),by
          rw [card_union_of_disjoint dis,hA,hRr]; omega⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,fam⟩,subset_union_left⟩,rfl⟩
    rw [hm,card_image_of_injOn]
    · rw [card_powersetCard,card_sdiff_of_subset hAU,hU,hA]
    · intro R hR S hS e
      have h1 := congrArg Prod.snd e
      have h2 := congrArg (fun W => W \ A) h1
      have disR : Disjoint R A := disjoint_left.mpr (fun x hx hxA =>
        (mem_sdiff.mp ((mem_powersetCard.mp hR).1 hx)).2 hxA)
      have disS : Disjoint S A := disjoint_left.mpr (fun x hx hxA =>
        (mem_sdiff.mp ((mem_powersetCard.mp hS).1 hx)).2 hxA)
      change (A ∪ R) \ A = (A ∪ S) \ A at h2
      rw [union_comm A R,union_comm A S,union_sdiff_cancel_right disR,union_sdiff_cancel_right disS] at h2
      exact h2
  have left : I.card = T.card*(5 : ℕ).choose (r-3) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := T) (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1)]
    rw [sum_congr rfl fibers,sum_const,nsmul_eq_mul]
    rfl
  have right (W : Finset V) (hw : W ∈ C) :
      (I.filter (fun p => p.2 = W)).card = (T.filter (fun A => A ⊆ W)).card := by
    have eq : I.filter (fun p => p.2 = W) =
        (T.filter (fun A => A ⊆ W)).image (fun A => (A,W)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hp,hc⟩ := mem_filter.mp hp
        exact mem_image.mpr ⟨p.1,mem_filter.mpr ⟨(mem_product.mp hp).1,he ▸ hc⟩,Prod.ext rfl he.symm⟩
      · rintro hp
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
        obtain ⟨ha,hc⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hw⟩,hc⟩,rfl⟩
    rw [eq,card_image_of_injOn (fun A _ B _ e => congrArg Prod.fst e)]
  have n : (C.filter (fun W => W ∈ F)).card ≤ (F.filter (fun A => A.card = r)).card :=
    card_le_card (fun W hw => mem_filter.mpr ⟨(mem_filter.mp hw).2,(mem_powersetCard.mp (mem_filter.mp hw).1).2⟩)
  have cap := sum_le_sum hbound
  change (∑ W ∈ C, (T.filter (fun A => A ⊆ W)).card) ≤ _ at cap
  simp only [sum_add_distrib,sum_const,← sum_filter,nsmul_eq_mul] at cap
  have ccard : C.card = (8 : ℕ).choose r := by rw [card_powersetCard,hU]
  rw [ccard] at cap
  have hc : I.card = ∑ W ∈ C, (T.filter (fun A => A ⊆ W)).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := C) (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).2)]
    exact sum_congr rfl right
  rw [← hc,left] at cap
  exact cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right δ n) _)

/-- Missing quintics contain at most four triples; missing sextics contain
at most ten. The resulting incidence bounds relate the three ranks. -/
theorem eight_triple_quintic_sextic_incidence
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let t := (F.filter (fun A => A.card = 3)).card
    10*t ≤ 224+6*(F.filter (fun A => A.card = 5)).card ∧
      t ≤ 28+(F.filter (fun A => A.card = 6)).card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let inside (W : Finset V) := T.filter (fun A => A ⊆ W)
  have prop (W : Finset V) (A : Finset V) (ha : A ∈ inside W) :
      A ∈ F ∧ A.card = 3 ∧ A ⊆ W := by
    obtain ⟨ht,hs⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hs⟩
  have simple (W : Finset V) : inside W ⊆ W.powersetCard 3 :=
    fun A ha => mem_powersetCard.mpr ⟨(prop _ _ ha).2.2,(prop _ _ ha).2.1⟩
  have fives (W : Finset V) (hW : W ∈ U.powersetCard 5) :
      (inside W).card ≤ 4 + (if W ∈ F then 6 else 0) := by
    obtain ⟨hWU,hW5⟩ := mem_powersetCard.mp hW
    by_cases hWF : W ∈ F
    · rw [if_pos hWF]
      have h := card_le_card (simple W)
      rwa [card_powersetCard,hW5] at h
    rw [if_neg hWF,add_zero]
    have c : (U \ W).card = 3 := by rw [card_sdiff_of_subset hWU,hU,hW5]
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (U \ W).card)
    let X := insert x W
    have hX : X.card = 6 := by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,hW5]
    apply six_two_intersecting_triples_le_four (inside W) X hX
      (fun A ha => ⟨(prop _ _ ha).2.2.trans (subset_insert ..),(prop _ _ ha).2.1⟩)
    intro A ha B hb
    obtain ⟨haF,hA3,hAs⟩ := prop W A ha
    obtain ⟨hbF,hB3,hBs⟩ := prop W B hb
    by_contra! hin
    have hh := card_union_add_card_inter A B
    have he : A ∪ B = W := eq_of_subset_of_card_le (union_subset hAs hBs) (by omega)
    exact hWF (he ▸ hu _ haF _ hbF)
  have sixes (W : Finset V) (hW : W ∈ U.powersetCard 6) :
      (inside W).card ≤ 10 + (if W ∈ F then 10 else 0) := by
    obtain ⟨_,hW6⟩ := mem_powersetCard.mp hW
    by_cases hWF : W ∈ F
    · rw [if_pos hWF]
      have h := card_le_card (simple W)
      rwa [card_powersetCard,hW6] at h
    rw [if_neg hWF,add_zero]
    let A := inside W
    let C := W.powersetCard 3
    have sc : A ⊆ C := simple W
    have other : A.card ≤ (C \ A).card := by
      apply card_le_card_of_injOn (fun R => W \ R)
      · intro R hr
        obtain ⟨hf,h3,hs⟩ := prop W R hr
        apply mem_sdiff.mpr
        refine ⟨mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,hW6,h3]⟩,?_⟩
        intro hm
        have hh := hu R hf _ (prop W _ hm).1
        rw [union_comm,sdiff_union_of_subset hs] at hh
        exact hWF hh
      · intro R hr P hp he
        change W \ R = W \ P at he
        have e (X : Finset V) (hx : X ⊆ W) : W \ (W \ X) = X := by
          ext a
          simp only [mem_sdiff,not_and,not_not]
          exact ⟨fun h => h.2 h.1,fun h => ⟨hx h,fun _ => h⟩⟩
        have h := congrArg (fun X => W \ X) he
        rw [e _ (prop W R hr).2.2,e _ (prop W P hp).2.2] at h
        exact h
    rw [card_sdiff_of_subset sc] at other
    have cap : C.card = 20 := by rw [card_powersetCard,hW6]; decide
    change A.card ≤ 10
    omega
  have hc5 := triple_incidence F U 5 4 6 hU hsub (by decide) fives
  have hc6 := triple_incidence F U 6 10 10 hU hsub (by decide) sixes
  change T.card*10 ≤ 56*4+_ at hc5
  change T.card*10 ≤ 28*10+_ at hc6
  change 10*T.card ≤ _ ∧ T.card ≤ _
  exact ⟨by omega,by omega⟩

#print axioms eight_triples_pair_budget
#print axioms eight_triple_quintic_sextic_incidence
end UnionClosedBoundary
