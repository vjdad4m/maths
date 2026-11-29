import OMAReductions.R_mo_490051_R1_H2_R1
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Powerset

open Finset

namespace UnionClosedBoundary

variable {V : Type*} [DecidableEq V]

def contribution (x : V) (A : Finset V) : ℤ :=
  if x ∈ A then A.card else -(A.card : ℤ) - 1

def score (F : Finset (Finset V)) (x : V) : ℤ :=
  ∑ A ∈ F, contribution x A

theorem score_nonneg_iff (F : Finset (Finset V)) (x : V) :
    0 ≤ score F x ↔
      (∑ A ∈ F.filter (fun A => x ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => x ∈ A), A.card := by
  rw [score, ← sum_filter_add_sum_filter_not F (fun A => x ∈ A)]
  have hp : ∀ A ∈ F.filter (fun A => x ∈ A), contribution x A = (A.card : ℤ) := by
    intro A hA
    simp [contribution, (mem_filter.mp hA).2]
  have hn : ∀ A ∈ F.filter (fun A => x ∉ A),
      contribution x A = -((A.card : ℤ) + 1) := by
    intro A hA
    rw [contribution, if_neg (mem_filter.mp hA).2, neg_add, Int.sub_eq_add_neg]
  rw [sum_congr rfl hp, sum_congr rfl hn, sum_neg_distrib]
  rw [← sub_eq_add_neg, sub_nonneg]
  have tad (A : Finset V) : (A.card : ℤ) + 1 = ((A.card + 1 : ℕ) : ℤ) := by norm_cast
  simp only [tad, ← Nat.cast_sum, Int.ofNat_le]


/-- For a two-element member, its two elements have nonnegative combined score.
Partition the family by deleting the pair. The full four corners sum to zero,
and union closure guarantees the positive top corner in each occupied fiber. -/
theorem pair_score (F : Finset (Finset V)) {x y : V} (hxy : x ≠ y)
    (hp : ({x,y} : Finset V) ∈ F)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    0 ≤ score F x + score F y := by
  classical
  let P : Finset V := {x,y}
  let g : Finset V → Finset V := fun A => A \ P
  let w : Finset V → ℤ := fun A => contribution x A + contribution y A
  have px : x ∈ P := by simp [P]
  have py : y ∈ P := by simp [P]
  have yx : y ≠ x := Ne.symm hxy
  have hfiber (T : Finset V) (ht : T ∈ F.image g) :
      0 ≤ ∑ A ∈ F.filter (fun A => g A = T), w A := by
    obtain ⟨A,hA,he⟩ := mem_image.mp ht
    have xT : x ∉ T := by rw [← he]; simp [g,px]
    have yT : y ∉ T := by rw [← he]; simp [g,py]
    let C : Finset (Finset V) := {T, insert x T, insert y T, T ∪ P}
    have topF : T ∪ P ∈ F := by
      rw [← he, show g A ∪ P = A ∪ P from sdiff_union_self_eq_union]
      exact hu A hA P hp
    have topg : g (T ∪ P) = T := by
      ext z
      have nz (hz : z ∈ T) : z ∉ P := by
        simp only [P,mem_insert,mem_singleton]
        rintro (rfl | rfl) <;> contradiction
      simp only [g,mem_sdiff,mem_union]
      exact ⟨fun ⟨h,hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h,nz h⟩⟩
    have topMem : T ∪ P ∈ F.filter (fun A => g A = T) :=
      mem_filter.mpr ⟨topF,topg⟩
    have sub : F.filter (fun A => g A = T) ⊆ C := by
      intro S hS
      have hs : g S = T := (mem_filter.mp hS).2
      have hz (z : V) (zx : z ≠ x) (zy : z ≠ y) : z ∈ S ↔ z ∈ T := by
        rw [← hs]
        simp [g,P,zx,zy]
      simp only [C,mem_insert,mem_singleton]
      by_cases sx : x ∈ S <;> by_cases sy : y ∈ S
      · right; right; right
        ext z
        by_cases zx : z = x
        · subst z; simp [px,sx]
        by_cases zy : z = y
        · subst z; simp [py,sy]
        simpa [P,zx,zy] using hz z zx zy
      · right; left
        ext z
        by_cases zx : z = x
        · subst z; simp [sx]
        by_cases zy : z = y
        · subst z; simp [yx,sy,yT]
        simpa [zx] using hz z zx zy
      · right; right; left
        ext z
        by_cases zx : z = x
        · subst z; simp [hxy,sx,xT]
        by_cases zy : z = y
        · subst z; simp [sy]
        simpa [zy] using hz z zx zy
      · left
        ext z
        by_cases zx : z = x
        · subst z; simp [sx,xT]
        by_cases zy : z = y
        · subst z; simp [sy,yT]
        exact hz z zx zy
    have wx : w (insert x T) = -1 := by simp [w,contribution,yx,yT]; omega
    have wy : w (insert y T) = -1 := by simp [w,contribution,hxy,xT,add_comm]; omega
    have wT : w T = -(T.card : ℤ) - 1 + (-(T.card : ℤ) - 1) := by
      simp [w,contribution,xT,yT]
    have tu : T ∪ P = insert x (insert y T) := by ext z; simp [P]
    have wtop : w (T ∪ P) = 2 * ((T.card : ℤ) + 2) := by
      rw [tu]
      simp [w,contribution,hxy,xT,yT,card_insert_of_notMem]
      omega
    have tn : T ≠ T ∪ P := fun e => xT (e ▸ mem_union_right T px)
    have xn : insert x T ≠ T ∪ P := fun e => by
      have h : y ∈ insert x T := e.symm ▸ mem_union_right T py
      simp [yx,yT] at h
    have yn : insert y T ≠ T ∪ P := fun e => by
      have h : x ∈ insert y T := e.symm ▸ mem_union_right T px
      simp [hxy,xT] at h
    have xy : insert x T ≠ insert y T := fun e => by
      have h : x ∈ insert y T := e ▸ mem_insert_self x T
      simp [hxy,xT] at h
    have tx : T ≠ insert x T := fun e => xT (e.symm ▸ mem_insert_self x T)
    have ty : T ≠ insert y T := fun e => yT (e.symm ▸ mem_insert_self y T)
    have total : ∑ S ∈ C, w S = 0 := by
      simp [C, sum_insert, tn, xn, yn, xy, tx, ty, wx, wy, wT, wtop]
      omega
    have compare : (∑ S ∈ C, w S) ≤ ∑ S ∈ F.filter (fun A => g A = T), w S := by
      -- Use the order-reversed weight: the extra corners have nonnegative -w.
      have hh : (∑ S ∈ F.filter (fun A => g A = T), -w S) ≤ ∑ S ∈ C, -w S := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro S hS hmissing
        have ne : S ≠ T ∪ P := fun e => hmissing (e.symm ▸ topMem)
        simp only [C,mem_insert,mem_singleton] at hS
        rcases hS with (rfl | rfl | rfl | rfl)
        · rw [wT]; omega
        · rw [wx]; decide
        · rw [wy]; decide
        · exact (ne rfl).elim
      simpa only [sum_neg_distrib, neg_le_neg_iff] using hh
    simpa only [total] using compare
  rw [score,score,← sum_add_distrib]
  change 0 ≤ ∑ A ∈ F, w A
  rw [← sum_fiberwise_of_maps_to (t := F.image g) (fun A hA => mem_image_of_mem g hA) w]
  exact sum_nonneg (fun T ht => hfiber T ht)

/-- A family containing a pair satisfies the cardinality-weighted inequality. -/
theorem cardinalityWeighted_of_pair (F : Finset (Finset V)) {x y : V} (hxy : x ≠ y)
    (hp : ({x,y} : Finset V) ∈ F)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  have h := pair_score F hxy hp hu
  by_cases hx : 0 ≤ score F x
  · exact ⟨x,(score_nonneg_iff F x).1 hx⟩
  · exact ⟨y,(score_nonneg_iff F y).1 (by omega)⟩



/-- A set of size j contributes 2j²-(n-1)j-n to the total score. -/
theorem sum_contribution (U A : Finset V) (hA : A ⊆ U) :
    (∑ k ∈ U, contribution k A) =
      (A.card : ℤ) * A.card - ((U.card : ℤ) - A.card) * ((A.card : ℤ) + 1) := by
  classical
  rw [← sum_filter_add_sum_filter_not U (fun k => k ∈ A)]
  have hp : ∀ k ∈ U.filter (fun k => k ∈ A), contribution k A = (A.card : ℤ) := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hn : ∀ k ∈ U.filter (fun k => k ∉ A), contribution k A = -(A.card : ℤ) - 1 := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hpos : U.filter (fun k => k ∈ A) = A := by
    ext k
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => hA h
  have hneg : U.filter (fun k => k ∉ A) = U \ A := by ext k; simp
  rw [sum_congr rfl hp,sum_congr rfl hn,hpos,hneg,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_sdiff_of_subset hA,Int.ofNat_sub (card_le_card hA)]
  ring

/-- With no singletons or pairs, total score suffices on at most five elements. -/
theorem cardinalityWeighted_small_no_short (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hne : U.Nonempty) (hU : U.card ≤ 5)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w : Finset V → ℤ := fun A => ∑ k ∈ U, contribution k A
  have n3 := hshort U htop hne
  have wtop : w U = (U.card : ℤ) * U.card := by
    dsimp [w]
    simp [sum_contribution U U (Subset.rfl)]
  have wempty : w ∅ = -(U.card : ℤ) := by
    dsimp [w]
    simp [sum_contribution U ∅ (empty_subset U)]
  let L := insert U (F.filter (fun A => A = ∅))
  have hLF : L ⊆ F := by
    intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact htop
    · exact (mem_filter.mp ha).1
  have hrest (A : Finset V) (ha : A ∈ F) (hnL : A ∉ L) : 0 ≤ w A := by
    have ne : A.Nonempty := by
      by_contra hn
      exact hnL (mem_insert_of_mem (mem_filter.mpr ⟨ha, not_nonempty_iff_eq_empty.mp hn⟩))
    have h3 := hshort A ha ne
    have hle := card_le_card (hsub A ha)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha)]
    rcases (show U.card = 3 ∨ U.card = 4 ∨ U.card = 5 by omega) with hn | hn | hn <;>
      rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with hj | hj | hj <;>
      rw [hn,hj] <;> decide
  have hj : 0 ≤ ∑ A ∈ L, w A := by
    have hh : U ∉ F.filter (fun A => A = ∅) := by simp [hne.ne_empty]
    rw [show L = insert U (F.filter (fun A => A = ∅)) by rfl,sum_insert hh,wtop]
    by_cases he : (∅ : Finset V) ∈ F
    · have ee : F.filter (fun A => A = ∅) = {∅} := by
        ext A; simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
        rintro rfl; exact he
      rw [ee,sum_singleton,wempty]
      rcases (show U.card = 3 ∨ U.card = 4 ∨ U.card = 5 by omega) with hn | hn | hn <;>
        rw [hn] <;> decide
    · have ee : F.filter (fun A => A = ∅) = ∅ := by
        ext A
        simp only [mem_filter,notMem_empty,iff_false]
        rintro ⟨h,rfl⟩
        exact he h
      rw [ee,sum_empty,add_zero]
      rcases (show U.card = 3 ∨ U.card = 4 ∨ U.card = 5 by omega) with hn | hn | hn <;>
        rw [hn] <;> decide
  have htotal : 0 ≤ ∑ A ∈ F, w A :=
    hj.trans (sum_le_sum_of_subset_of_nonneg hLF hrest)
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  by_contra h
  have hneg : ∀ k ∈ U, score F k < 0 := by
    intro k _
    exact lt_of_not_ge (fun hk => h ⟨k,(score_nonneg_iff F k).1 hk⟩)
  exact (not_lt_of_ge hsum) (sum_neg hneg hne)



/-- Adding a fixed nonempty set to disjoint members gives the desired injection. -/
theorem cardinalityWeighted_toggle (F : Finset (Finset V)) (B : Finset V) (k : V)
    (hBF : B ∈ F) (hk : k ∈ B)
    (hunion : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (ht : ∀ A ∈ F.filter (fun A => k ∉ A), Disjoint A B) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  refine ⟨k,?_⟩
  have hd (A : Finset V) (hA : A ∈ F.filter (fun A => k ∉ A)) : Disjoint A B :=
    ht A hA
  let D := F.filter (fun A => k ∉ A)
  let E := F.filter (fun A => k ∈ A)
  let f := fun A : Finset V => A ∪ B
  have hsub : D.image f ⊆ E := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨hunion A (mem_filter.mp hA).1 B hBF, mem_union_right A hk⟩
  have inj : Set.InjOn f D := by
    intro A hA A' hA' eq
    have recover (S : Finset V) (hs : Disjoint S B) : (S ∪ B) \ B = S := by
      ext i
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h | h,hnB⟩
        · exact h
        · exact False.elim (hnB h)
      · intro h
        exact ⟨Or.inl h,fun hb => Finset.disjoint_left.mp hs h hb⟩
    change A ∪ B = A' ∪ B at eq
    rw [← recover A (hd A hA),← recover A' (hd A' hA'),eq]
  change (∑ A ∈ D, (A.card + 1)) ≤ ∑ A ∈ E, A.card
  calc
    _ ≤ ∑ A ∈ D, (f A).card := by
      apply sum_le_sum
      intro A hA
      change A.card + 1 ≤ (A ∪ B).card
      rw [card_union_of_disjoint (hd A hA)]
      exact Nat.add_le_add_left (card_pos.mpr ⟨k,hk⟩) _
    _ = ∑ A ∈ D.image f, A.card := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset hsub

/-- The cardinality-weighted union-closed conjecture on at most five elements. -/
theorem cardinalityWeighted_five (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 5) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h1 : ∃ x : V, ({x} : Finset V) ∈ F
  · obtain ⟨x,hx⟩ := h1
    apply cardinalityWeighted_toggle F {x} x hx (by simp) hu
    intro A hA
    simpa using (mem_filter.mp hA).2
  by_cases h2 : ∃ x y : V, x ≠ y ∧ ({x,y} : Finset V) ∈ F
  · obtain ⟨x,y,hxy,hp⟩ := h2
    exact cardinalityWeighted_of_pair F hxy hp hu
  have hm (S : Finset (Finset V)) (hSF : S ⊆ F) (hS : S.Nonempty) : S.biUnion id ∈ F := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases hh : S.Nonempty
      · exact hu A (hSF (mem_insert_self A S)) _ (ih (subset_insert _ _ |>.trans hSF) hh)
      · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp hh
        simpa [eq] using hSF (mem_insert_self A S)
  obtain ⟨A,hA,x,hx⟩ := hne
  have htop := hm F Subset.rfl ⟨A,hA⟩
  have hsub (A : Finset V) (hA : A ∈ F) : A ⊆ F.biUnion id := subset_biUnion_of_mem id hA
  apply cardinalityWeighted_small_no_short F _ htop ⟨x,hsub A hA hx⟩ hU hsub
  intro B hB hBne
  rcases (show 1 ≤ B.card from card_pos.mpr hBne) with hpos
  by_contra h
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact h1 ⟨x,hB⟩
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact h2 ⟨x,y,hxy,hB⟩


end UnionClosedBoundary

namespace UnionClosedBoundary

open Finset
variable {V : Type*} [DecidableEq V]

/-- In a six-element universe, all but two triples map to a four- or
five-element member by adjoining a fixed triple. Each fiber has size at most three. -/
theorem triple_count_bound (F : Finset (Finset V)) (U : Finset V)
    (hn : U.card = 6) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (F.filter (fun A => A.card = 3)).card ≤
      2 + 3 * (F.filter (fun A => A.card = 4 ∨ A.card = 5)).card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let L := F.filter (fun A => A.card = 4 ∨ A.card = 5)
  by_cases ht : T.Nonempty
  · obtain ⟨B,hB⟩ := ht
    obtain ⟨hBF,hb⟩ := mem_filter.mp hB
    let g : Finset V → Finset V := fun A => A ∪ B
    let D := T.filter (fun A => (g A).card = 4 ∨ (g A).card = 5)
    let E := T.filter (fun A => ¬ ((g A).card = 4 ∨ (g A).card = 5))
    have he : E.card ≤ 2 := by
      calc
        E.card ≤ ({B,U \ B} : Finset (Finset V)).card := by
          apply card_le_card
          intro A hA
          obtain ⟨ha,hno⟩ := mem_filter.mp hA
          obtain ⟨hAF,hac⟩ := mem_filter.mp ha
          have hAU := hsub A hAF
          have hBU := hsub B hBF
          have hlo : B.card ≤ (g A).card := card_le_card subset_union_right
          have hhi : (g A).card ≤ U.card := card_le_card (union_subset hAU hBU)
          rcases (show (g A).card = 3 ∨ (g A).card = 6 by omega) with h3 | h6
          · have ee : g A = B := (eq_of_subset_of_card_le (show B ⊆ g A from subset_union_right) (by omega)).symm
            have hs : A ⊆ B := ee ▸ subset_union_left
            exact mem_insert_self _ _ |> fun hh => (eq_of_subset_of_card_le hs (by omega)).symm ▸ hh
          · have ec := card_sdiff_add_card A B
            change (A \ B).card + B.card = (g A).card at ec
            have hs : A \ B = A := eq_of_subset_of_card_le sdiff_subset (by omega)
            have hss : A ⊆ U \ B := by
              rw [← hs]
              intro i hi
              exact mem_sdiff.mpr ⟨hAU (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
            have hc : (U \ B).card = 3 := by rw [card_sdiff_of_subset hBU,hn,hb]
            have eq := eq_of_subset_of_card_le hss (by omega)
            exact mem_insert_of_mem (mem_singleton.mpr eq)
        _ ≤ 2 := card_insert_le _ _
    have hm : Set.MapsTo g D L := by
      intro A ha
      obtain ⟨hAT,hg⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hu A (mem_filter.mp hAT).1 B hBF,hg⟩
    have hfib (C : Finset V) (hc : C ∈ L) :
        (D.filter (fun A => g A = C)).card ≤ 3 := by
      let f : Finset V → Finset V := fun A => A ∩ B
      let j : ℕ := 6 - C.card
      have inter_card (A : Finset V) (ha : A ∈ D.filter (fun A => g A = C)) : (f A).card = j := by
        obtain ⟨had,hac⟩ := mem_filter.mp ha
        have h3 := (mem_filter.mp (mem_filter.mp had).1).2
        have eq := card_union_add_card_inter A B
        change (g A).card + (f A).card = A.card + B.card at eq
        rw [hac,h3,hb] at eq
        dsimp [j]
        omega
      calc
        _ ≤ (B.powersetCard j).card := by
          apply card_le_card_of_injOn f
          · intro A ha
            exact mem_powersetCard.mpr ⟨inter_subset_right,inter_card A ha⟩
          · intro A ha A' ha' ee
            have e1 := (mem_filter.mp ha).2
            have e2 := (mem_filter.mp ha').2
            change A ∩ B = A' ∩ B at ee
            change A ∪ B = C at e1
            change A' ∪ B = C at e2
            ext x
            by_cases hx : x ∈ B
            · have hs := congrArg (fun S : Finset V => x ∈ S) ee
              simpa [mem_inter,hx] using hs
            · have hs := congrArg (fun S : Finset V => x ∈ S) (e1.trans e2.symm)
              simpa [mem_union,hx] using hs
        _ = 3 := by
          rw [card_powersetCard,hb]
          rcases (mem_filter.mp hc).2 with h4 | h5
          · simp [j,h4]
          · simp [j,h5]
    have hd : D.card ≤ 3 * L.card := by
      calc
        _ = ∑ C ∈ L, (D.filter (fun A => g A = C)).card :=
          card_eq_sum_card_fiberwise hm
        _ ≤ ∑ _ ∈ L, 3 := sum_le_sum hfib
        _ = _ := by simp [mul_comm]
    have hh : D.card + E.card = T.card := card_filter_add_card_filter_not _
    change T.card ≤ 2 + 3 * L.card
    omega
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp ht
    change T.card ≤ _
    simp [he]


theorem cardinalityWeighted_exact_six_no_short (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hn : U.card = 6) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w : Finset V → ℤ := fun A => ∑ k ∈ U, contribution k A
  let lo : Finset V → ℤ := fun A => (if A = U then 36 else 0) +
    (if A.card = 0 then -6 else 0) + (if A.card = 3 then -3 else 0) +
    (if A.card = 4 ∨ A.card = 5 then 6 else 0)
  have hp (A : Finset V) (hA : A ∈ F) : lo A ≤ w A := by
    have hmax : A.card ≤ 6 := hn ▸ card_le_card (hsub A hA)
    have hs : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hne : A.Nonempty
      · exact Or.inr (hshort A hA hne)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
    have he : A = U ↔ A.card = 6 := by
      constructor
      · rintro rfl
        exact hn
      · intro h6
        exact eq_of_subset_of_card_le (hsub A hA) (by omega)
    dsimp [lo,w]
    simp only [he,sum_contribution U A (hsub A hA),hn]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 by omega)
      with h | h | h | h | h <;> rw [h] <;> decide
  let T := F.filter (fun A => A.card = 3)
  let L := F.filter (fun A => A.card = 4 ∨ A.card = 5)
  let Z := F.filter (fun A => A.card = 0)
  have hc : T.card ≤ 2 + 3 * L.card := triple_count_bound F U hn hsub hu
  have ht : T.card ≤ 20 := by
    have hp : T ⊆ U.powersetCard 3 := by
      intro A hA
      exact mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩
    have he := card_le_card hp
    rwa [card_powersetCard,hn] at he
  have hz : Z.card ≤ 1 := by
    calc
      _ ≤ ({∅} : Finset (Finset V)).card := by
        apply card_le_card
        intro A ha
        exact mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp ha).2)
      _ = 1 := card_singleton _
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hlo : 0 ≤ ∑ A ∈ F, lo A := by
    dsimp [lo]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp only [← sum_filter,one,sum_const,nsmul_eq_mul]
    change 0 ≤ 36 + (Z.card : ℤ) * (-6) + (T.card : ℤ) * (-3) + (L.card : ℤ) * 6
    omega
  have htotal : 0 ≤ ∑ A ∈ F, w A := hlo.trans (sum_le_sum hp)
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  have hne : U.Nonempty := card_pos.mp (by omega)
  by_contra h
  exact (not_lt_of_ge hsum) (sum_neg
    (fun k _ => lt_of_not_ge (fun hk => h ⟨k,(score_nonneg_iff F k).1 hk⟩)) hne)


/-- The cardinality-weighted union-closed conjecture on at most six elements. -/
theorem cardinalityWeighted_six (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h5 : (F.biUnion id).card ≤ 5
  · exact cardinalityWeighted_five F hne hu h5
  have h6 : (F.biUnion id).card = 6 := by omega
  by_cases h1 : ∃ x : V, ({x} : Finset V) ∈ F
  · obtain ⟨x,hx⟩ := h1
    apply cardinalityWeighted_toggle F {x} x hx (by simp) hu
    intro A hA
    simpa using (mem_filter.mp hA).2
  by_cases h2 : ∃ x y : V, x ≠ y ∧ ({x,y} : Finset V) ∈ F
  · obtain ⟨x,y,hxy,hp⟩ := h2
    exact cardinalityWeighted_of_pair F hxy hp hu
  have hm (S : Finset (Finset V)) (hSF : S ⊆ F) (hS : S.Nonempty) : S.biUnion id ∈ F := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases hh : S.Nonempty
      · exact hu A (hSF (mem_insert_self A S)) _ (ih (subset_insert _ _ |>.trans hSF) hh)
      · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp hh
        simpa [eq] using hSF (mem_insert_self A S)
  obtain ⟨A,hA,_⟩ := hne
  have htop := hm F Subset.rfl ⟨A,hA⟩
  have hsub (A : Finset V) (hA : A ∈ F) : A ⊆ F.biUnion id := subset_biUnion_of_mem id hA
  apply cardinalityWeighted_exact_six_no_short F _ htop h6 hsub hu
  intro B hB hBne
  rcases (show 1 ≤ B.card from card_pos.mpr hBne) with hpos
  by_contra h
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact h1 ⟨x,hB⟩
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact h2 ⟨x,y,hxy,hB⟩


end UnionClosedBoundary

open Finset

theorem OMA.solution : OMA.R_mo_490051_R1_H2_R1.H1 := by
  classical
  intro n F hn hcover hu _ h
  rcases h with h | ⟨A,hA,h2⟩
  · obtain ⟨A,hA,h0⟩ := hcover ⟨0,hn⟩
    apply UnionClosedBoundary.cardinalityWeighted_six F ⟨A,hA,⟨_,h0⟩⟩ hu
    exact (card_le_univ _).trans (by simpa using h)
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    exact UnionClosedBoundary.cardinalityWeighted_of_pair F hxy hA hu
