import OMAReductions.R_mo_490051_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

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

namespace UnionClosedBoundary

open Finset
variable {V : Type*} [DecidableEq V]

def properPairs (D : Finset (Finset V)) (U : Finset V) : Finset (Finset V × Finset V) :=
  (D ×ˢ D).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∪ p.2 ≠ U)

theorem properPairs_lower (D : Finset (Finset V)) (U : Finset V) (r : ℕ)
    (hU : U.card = 2*r) (hD : ∀ A ∈ D, A ⊆ U ∧ A.card = r) :
    D.card * D.card ≤ (properPairs D U).card + 2*D.card := by
  let Q := (D ×ˢ D).filter (fun p => ¬ (p.1 ≠ p.2 ∧ p.1 ∪ p.2 ≠ U))
  have hQ (p : Finset V × Finset V) (hp : p ∈ Q) :
      p.1 ∈ D ∧ (p.2 = p.1 ∨ p.2 = U \ p.1) := by
    have hm := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm.1
    refine ⟨ha,?_⟩
    by_cases hab : p.1 = p.2
    · exact Or.inl hab.symm
    · right
      have hu : p.1 ∪ p.2 = U := by
        by_contra hh
        exact hm.2 ⟨hab,hh⟩
      have eq := card_union_add_card_inter p.1 p.2
      rw [hu,hU,(hD _ ha).2,(hD _ hb).2] at eq
      have hi : p.1 ∩ p.2 = ∅ := card_eq_zero.mp (by omega)
      ext x
      constructor
      · intro hx
        refine mem_sdiff.mpr ⟨(hD _ hb).1 hx, ?_⟩
        intro hx'
        have h : x ∈ p.1 ∩ p.2 := mem_inter.mpr ⟨hx',hx⟩
        simp [hi] at h
      · intro hx
        obtain ⟨hxU,hxA⟩ := mem_sdiff.mp hx
        rw [← hu] at hxU
        exact (mem_union.mp hxU).resolve_left hxA
  have hcap (A : Finset V) : (Q.filter (fun p => p.1 = A)).card ≤ 2 := by
    calc
      _ ≤ ({A,U \ A} : Finset (Finset V)).card := by
        apply card_le_card_of_injOn Prod.snd
        · intro p hp
          obtain ⟨hP,hE⟩ := mem_filter.mp hp
          rcases (hQ p hP).2 with h | h <;> simp [h,hE]
        · intro p hp q hq he
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      _ ≤ 2 := by
        simpa using (card_insert_le (s := ({U \ A} : Finset (Finset V))) A)
  have hcard : Q.card ≤ 2*D.card := by
    calc
      _ = ∑ A ∈ D, (Q.filter (fun p => p.1 = A)).card :=
        card_eq_sum_card_fiberwise (fun p hp => (hQ p hp).1)
      _ ≤ ∑ _ ∈ D, 2 := sum_le_sum (fun A _ => hcap A)
      _ = _ := by simp [mul_comm]
  have hsum := card_filter_add_card_filter_not (s := D ×ˢ D)
    (fun p => p.1 ≠ p.2 ∧ p.1 ∪ p.2 ≠ U)
  change (properPairs D U).card + Q.card = _ at hsum
  rw [card_product] at hsum
  omega

/-- For each ordered pair with fixed union C, choose A ⊆ C and then A ∩ B.
The missing part C \ A of B is forced. -/
theorem properPairs_fiber_le (D : Finset (Finset V)) (U C : Finset V) (r : ℕ)
    (hD : ∀ A ∈ D, A.card = r) :
    ((properPairs D U).filter (fun p => p.1 ∪ p.2 = C)).card ≤
      (C.card.choose r) * (r.choose (2*r-C.card)) := by
  let W := (properPairs D U).filter (fun p => p.1 ∪ p.2 = C)
  let K := C.powersetCard r
  have hval (p : Finset V × Finset V) (hp : p ∈ W) :
      p.1 ⊆ C ∧ p.1.card = r ∧ p.2.card = r ∧ p.1 ∪ p.2 = C := by
    obtain ⟨hP,hE⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hP).1
    exact ⟨hE ▸ subset_union_left,hD _ ha,hD _ hb,hE⟩
  have hm : ∀ p ∈ W, p.1 ∈ K :=
    fun p hp => mem_powersetCard.mpr ⟨(hval p hp).1,(hval p hp).2.1⟩
  have hf (A : Finset V) (ha : A ∈ K) :
      (W.filter (fun p => p.1 = A)).card ≤ r.choose (2*r-C.card) := by
    have ar := (mem_powersetCard.mp ha).2
    calc
      _ ≤ (A.powersetCard (2*r-C.card)).card := by
        apply card_le_card_of_injOn (fun p => p.1 ∩ p.2)
        · intro p hp
          obtain ⟨hP,hE⟩ := mem_filter.mp hp
          obtain ⟨_,ha',hb',hu⟩ := hval p hP
          have hC := card_union_add_card_inter p.1 p.2
          rw [hu,ha',hb'] at hC
          exact mem_powersetCard.mpr ⟨hE ▸ inter_subset_left, by change (p.1 ∩ p.2).card = _; omega⟩
        · intro p hp q hq he
          obtain ⟨hp',hpA⟩ := mem_filter.mp hp
          obtain ⟨hq',hqA⟩ := mem_filter.mp hq
          have h1 := hpA.trans hqA.symm
          have hU := (hval p hp').2.2.2.trans (hval q hq').2.2.2.symm
          refine Prod.ext h1 ?_
          ext x
          by_cases hx : x ∈ p.1
          · have h := congrArg (fun X : Finset V => x ∈ X) he
            simpa [mem_inter,← h1,hx] using iff_of_eq h
          · have h := congrArg (fun X : Finset V => x ∈ X) hU
            simpa [mem_union,← h1,hx] using iff_of_eq h
      _ = _ := by rw [card_powersetCard,ar]
  calc
    W.card = ∑ A ∈ K, (W.filter (fun p => p.1 = A)).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ K, r.choose (2*r-C.card) := sum_le_sum hf
    _ = _ := by simp [K,card_powersetCard]


end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def mixedPairs (D E : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  (D ×ˢ E).filter (fun p => ¬ p.1 ⊆ p.2)

/-- Each noncontributing mixed pair has its second set containing the first.
The second set is then determined by the extra elements outside the first. -/
theorem mixedPairs_lower (D E : Finset (Finset V)) (U : Finset V) (r s : ℕ)
    (hD : ∀ A ∈ D, A ⊆ U ∧ A.card = r)
    (hE : ∀ B ∈ E, B ⊆ U ∧ B.card = s) :
    D.card * E.card ≤ (mixedPairs D E).card + D.card * ((U.card-r).choose (s-r)) := by
  let Q := (D ×ˢ E).filter (fun p => p.1 ⊆ p.2)
  have hq (p : Finset V × Finset V) (hp : p ∈ Q) :
    p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 ⊆ p.2 := by
    exact ⟨(mem_product.mp (mem_filter.mp hp).1).1,
      (mem_product.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hf (A : Finset V) (ha : A ∈ D) :
      (Q.filter (fun p => p.1 = A)).card ≤ (U.card-r).choose (s-r) := by
    calc
      _ ≤ ((U \ A).powersetCard (s-r)).card := by
        apply card_le_card_of_injOn (fun p => p.2 \ A)
        · intro p hp
          obtain ⟨hp,he⟩ := mem_filter.mp hp
          obtain ⟨_,he',h⟩ := hq p hp
          rw [he] at h
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (hE _ he').1, by
            rw [card_sdiff_of_subset h,(hE _ he').2,(hD _ ha).2]⟩
        · intro p hp q hq' he
          obtain ⟨hp,hpA⟩ := mem_filter.mp hp
          obtain ⟨hq',hqA⟩ := mem_filter.mp hq'
          have hp' := (hq p hp).2.2
          have hq'' := (hq q hq').2.2
          rw [hpA] at hp'
          rw [hqA] at hq''
          refine Prod.ext (hpA.trans hqA.symm) ?_
          ext x
          by_cases hx : x ∈ A
          · simp [hp' hx,hq'' hx]
          · have h := congrArg (fun X : Finset V => x ∈ X) he
            simpa [mem_sdiff,hx] using iff_of_eq h
      _ = _ := by rw [card_powersetCard,card_sdiff_of_subset (hD _ ha).1,(hD _ ha).2]
  have hqcap : Q.card ≤ D.card * ((U.card-r).choose (s-r)) := by
    calc
      _ = ∑ A ∈ D, (Q.filter (fun p => p.1 = A)).card :=
        card_eq_sum_card_fiberwise (fun p hp => (hq p hp).1)
      _ ≤ ∑ _ ∈ D, (U.card-r).choose (s-r) := sum_le_sum hf
      _ = _ := by simp
  have hsum := card_filter_add_card_filter_not (s := D ×ˢ E) (fun p => p.1 ⊆ p.2)
  change Q.card + (mixedPairs D E).card = _ at hsum
  rw [card_product] at hsum
  omega

theorem mixedPairs_fiber_le (D E : Finset (Finset V)) (C : Finset V) (r s : ℕ)
    (hD : ∀ A ∈ D, A.card = r) (hE : ∀ B ∈ E, B.card = s) :
    ((mixedPairs D E).filter (fun p => p.1 ∪ p.2 = C)).card ≤
      D.card * r.choose (r+s-C.card) := by
  let P := (mixedPairs D E).filter (fun p => p.1 ∪ p.2 = C)
  have kv (p : Finset V × Finset V) (hp : p ∈ P) :
    p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 ∪ p.2 = C := by
    obtain ⟨hm,hu⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hm).1
    exact ⟨h1,h2,hu⟩
  have hf (A : Finset V) (ha : A ∈ D) :
      (P.filter (fun p => p.1 = A)).card ≤ r.choose (r+s-C.card) := by
    calc
      _ ≤ (A.powersetCard (r+s-C.card)).card := by
        apply card_le_card_of_injOn (fun p => p.1 ∩ p.2)
        · intro p hp
          obtain ⟨hP,hA⟩ := mem_filter.mp hp
          obtain ⟨hd,he,hu⟩ := kv p hP
          have eq := card_union_add_card_inter p.1 p.2
          rw [hu,hD _ hd,hE _ he] at eq
          exact mem_powersetCard.mpr ⟨hA ▸ inter_subset_left, by
            change (p.1 ∩ p.2).card = _
            omega⟩
        · intro p hp q hq he
          have h1 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
          have h2 := (kv p (mem_filter.mp hp).1).2.2.trans (kv q (mem_filter.mp hq).1).2.2.symm
          refine Prod.ext h1 ?_
          ext x
          by_cases hx : x ∈ p.1
          · have h := congrArg (fun X : Finset V => x ∈ X) he
            simpa [mem_inter,← h1,hx] using iff_of_eq h
          · have h := congrArg (fun X : Finset V => x ∈ X) h2
            simpa [mem_union,← h1,hx] using iff_of_eq h
      _ = _ := by rw [card_powersetCard,hD _ ha]
  calc
    P.card = ∑ A ∈ D, (P.filter (fun p => p.1 = A)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (kv p hp).1)
    _ ≤ ∑ _ ∈ D, r.choose (r+s-C.card) := sum_le_sum hf
    _ = _ := by simp


end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem card_union_gt_of_same_card (A B : Finset V) (he : A.card = B.card) (hne : A ≠ B) :
    A.card < (A ∪ B).card := by
  by_contra h
  have eA : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
  have eB : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (eA.trans eB.symm)

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Analytic order-seven bound, independent of the larger finite certificate. -/
theorem cardinalityWeighted_seven_at_most_nine_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 9) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_contra hfail
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let Z := F.filter (fun A => A.card = 0)
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  have ht9 : T.card ≤ 9 := hT
  have tFacts (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have total : (∑ A ∈ F, w A) ≤ -7 := by
    have hk (k : V) (_ : k ∈ U) : score F k ≤ -1 := by
      have h : score F k < 0 := lt_of_not_ge (fun hh => hfail ⟨k,(score_nonneg_iff F k).1 hh⟩)
      omega
    have hh := sum_le_sum hk
    simp only [sum_const,nsmul_eq_mul,hU] at hh
    have j : (∑ k ∈ U, score F k) ≤ -7 := by omega
    simpa only [score,sum_comm (s := U) (t := F)] using j
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have ranks (A : Finset V) (ha : A ∈ F) :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by
    have hle := card_le_card (hsub A ha)
    by_cases hn : A.Nonempty
    · have := hshort A ha hn
      omega
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
  have wEq (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 49 else 0) + (if A.card = 0 then -7 else 0) +
      (if A.card = 3 then -7 else 0) + (if A.card = 4 then 1 else 0) +
      (if A.card = 5 then 13 else 0) + (if A.card = 6 then 29 else 0) := by
    have he : A = U ↔ A.card = 7 := by
      constructor
      · rintro rfl
        exact hU
      · intro e
        exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases ranks A ha with r|r|r|r|r|r <;> rw [r] <;> decide
  rw [sum_congr rfl wEq] at total
  simp only [sum_add_distrib,← sum_filter,one,sum_const,nsmul_eq_mul] at total
  change (1 : ℤ)*49 + (Z.card : ℤ)*(-7) + (T.card : ℤ)*(-7) +
    (D.card : ℤ)*1 + (R.card : ℤ)*13 + (S.card : ℤ)*29 ≤ -7 at total
  have budget : 49 + D.card + 13*R.card + 29*S.card ≤ 7*T.card := by omega
  have hS : S.card = 0 := by omega
  have never6 (A : Finset V) (ha : A ∈ F) : A.card ≠ 6 := by
    intro he
    have hA : A ∈ S := mem_filter.mpr ⟨ha,he⟩
    rw [card_eq_zero.mp hS] at hA
    simp at hA
  have t7 : 7 ≤ T.card := by omega
  have unionRange (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card = 4 ∨ (A ∪ B).card = 5 := by
    have ha3 := (tFacts A ha).2
    have hb3 := (tFacts B hb).2
    have hgt := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne
    have hJ := card_union_add_card_inter A B
    have h6 := never6 _ (hu A (mem_filter.mp ha).1 B (mem_filter.mp hb).1)
    omega
  by_cases r0 : R.card = 0
  · have never5 (A : Finset V) (ha : A ∈ F) : A.card ≠ 5 := by
      intro he
      have hA : A ∈ R := mem_filter.mpr ⟨ha,he⟩
      rw [card_eq_zero.mp r0] at hA
      simp at hA
    obtain ⟨X,hX⟩ := card_pos.mp (show 0 < T.card by omega)
    have hP : 0 < (T.erase X).card := by rw [card_erase_of_mem hX]; omega
    obtain ⟨Y,hY⟩ := card_pos.mp hP
    obtain ⟨hne,hYT⟩ := mem_erase.mp hY
    let B := X ∪ Y
    have hbF : B ∈ F := hu X (mem_filter.mp hX).1 Y (mem_filter.mp hYT).1
    have hb4 : B.card = 4 := (unionRange X hX Y hYT hne.symm).resolve_right (never5 B hbF)
    have there (A : Finset V) (ha : A ∈ T) : A ⊆ B ∨ A = U \ B := by
      have hF := hu A (mem_filter.mp ha).1 B hbF
      have le := card_le_card (hsub _ hF)
      have hA3 := (tFacts A ha).2
      have hlo := card_le_card (subset_union_right (s₁ := A) (s₂ := B))
      have no5 := never5 _ hF
      have no6 := never6 _ hF
      by_cases he : (A ∪ B).card = 4
      · exact Or.inl ((eq_of_subset_of_card_le subset_union_right (by omega) :
          B = A ∪ B).symm ▸ subset_union_left)
      · have ht := eq_of_subset_of_card_le (hsub _ hF) (by omega)
        have hi := card_union_add_card_inter A B
        rw [ht,hU,hA3,hb4] at hi
        have nin : A ∩ B = ∅ := card_eq_zero.mp (by omega)
        right
        apply eq_of_subset_of_card_le
        · intro x hx
          refine mem_sdiff.mpr ⟨(tFacts A ha).1 hx,fun hb => ?_⟩
          have h : x ∈ A ∩ B := mem_inter.mpr ⟨hx,hb⟩
          simp [nin] at h
        · rw [card_sdiff_of_subset (hsub B hbF),hU,hA3,hb4]
    have cov : T ⊆ insert (U \ B) (B.powersetCard 3) := by
      intro A ha
      rcases there A ha with h|h
      · exact mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨h,(tFacts A ha).2⟩))
      · exact mem_insert.mpr (Or.inl h)
    have ht := card_le_card cov
    have hk := card_insert_le (s := B.powersetCard 3) (U \ B)
    have hb : (B.powersetCard 3).card = 4 := by rw [card_powersetCard,hb4]; decide
    rw [hb] at hk
    omega
  · have hr1 : R.card = 1 := by omega
    have hd1 : D.card ≤ 1 := by omega
    have htE : T.card = 9 := by omega
    let P := mixedPairs T T
    have hpL := mixedPairs_lower T T U 3 3 tFacts tFacts
    rw [hU] at hpL
    norm_num [Nat.choose] at hpL
    have hp : 72 ≤ P.card := by
      change T.card * T.card ≤ P.card + T.card at hpL
      rw [htE] at hpL
      omega
    let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
    have prop (p : Finset V × Finset V) (hp : p ∈ P) :
        p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 4 ∨ (p.1 ∪ p.2).card = 5) := by
      obtain ⟨hh,hn⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      have hne : p.1 ≠ p.2 := fun e => hn (e ▸ Subset.rfl)
      exact ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,unionRange _ ha _ hb hne⟩
    have each (A : Finset V) (_ : A ∈ F) : cnt A ≤
        (if A.card = 4 then 12 else 0) + (if A.card = 5 then 30 else 0) := by
      have fiber := properPairs_fiber_le T U A 3 (fun X hX => (tFacts X hX).2)
      have inclusion : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
          (properPairs T U).filter (fun p => p.1 ∪ p.2 = A) := by
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have hh := (prop p hp).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun e => hn (e ▸ Subset.rfl),?_⟩,he⟩
        intro e
        rw [e,hU] at hh
        omega
      have b := (card_le_card inclusion).trans fiber
      change cnt A ≤ _ at b
      by_cases hA4 : A.card = 4
      · rw [hA4] at b ⊢
        norm_num [Nat.choose] at b ⊢
        exact b
      by_cases hA5 : A.card = 5
      · rw [hA5] at b ⊢
        norm_num [Nat.choose] at b ⊢
        exact b
      have hz' : cnt A = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp'
        obtain ⟨hp',he⟩ := mem_filter.mp hp'
        have hh := (prop p hp').2
        rw [he] at hh
        exact hh.elim hA4 hA5
      rw [hz']
      exact Nat.zero_le _
    have sums := sum_le_sum each
    rw [sum_add_distrib] at sums
    simp only [← sum_filter,sum_const,nsmul_eq_mul] at sums
    change (∑ A ∈ F, cnt A) ≤ D.card*12 + R.card*30 at sums
    have eq : P.card = ∑ A ∈ F, cnt A := card_eq_sum_card_fiberwise (fun p hp => (prop p hp).1)
    omega

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A common five-element container makes every nonempty proper member
nonnegative after averaging over those five elements, not all eight. -/
theorem cardinalityWeighted_seven_of_five_container (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 7) (hC : C.card = 5) (hCU : C ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hc : ∀ A ∈ F, A ≠ U → A ⊆ C) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) := ∑ k ∈ C, contribution k A
  let f (A : Finset V) : ℤ := (if A = U then 35 else 0) + (if A.card = 0 then -5 else 0)
  have hEach (A : Finset V) (hA : A ∈ F) : f A ≤ w A := by
    by_cases hAU : A = U
    · subst A
      have htopw : w U = 35 := by
        dsimp only [w]
        have hconst (k : V) (hk : k ∈ C) : contribution k U = 7 := by
          simp [contribution,hU,hCU hk]
        rw [sum_congr rfl hconst]
        simp [hC]
      have hn : U ≠ ∅ := (card_pos.mp (by omega)).ne_empty
      simp [f,hn,htopw]
    · have hsub := hc A hA hAU
      have hle : A.card ≤ 5 := hC ▸ card_le_card hsub
      have cases : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by
        by_cases hn : A.Nonempty
        · have := hshort A hA hn
          omega
        · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
      dsimp [f,w]
      rw [sum_contribution C A hsub,hC]
      simp only [hAU,if_false,zero_add]
      rcases cases with e|e|e|e <;> rw [e] <;> decide
  let Z := F.filter (fun A => A.card = 0)
  have hZ : Z.card ≤ 1 := card_le_one.mpr (fun A hA B hB =>
    (card_eq_zero.mp (mem_filter.mp hA).2).trans (card_eq_zero.mp (mem_filter.mp hB).2).symm)
  have top : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hpos : 0 ≤ ∑ A ∈ F, f A := by
    simp only [f,sum_add_distrib,← sum_filter,top,sum_const,nsmul_eq_mul]
    change 0 ≤ (1 : ℤ) * 35 + (Z.card : ℤ) * (-5)
    omega
  have total : 0 ≤ ∑ k ∈ C, score F k := by
    simp only [score,sum_comm (s := C) (t := F)]
    exact hpos.trans (sum_le_sum hEach)
  by_contra hn
  exact (not_lt_of_ge total) (sum_neg
    (fun k _ => lt_of_not_ge (fun hk => hn ⟨k,(score_nonneg_iff F k).1 hk⟩))
    (card_pos.mp (by omega)))

/-- If size six is absent, the two missing elements of any five-set
occur together in every member of a seven-element family. -/
theorem five_missing_pair (F : Finset (Finset V)) (U C : Finset V)
    (hU : U.card = 7) (hC : C.card = 5) (hcF : C ∈ F)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h6 : ∀ A ∈ F, A.card ≠ 6)
    (A : Finset V) (hA : A ∈ F) : A ⊆ C ∨ U \ C ⊆ A := by
  classical
  by_cases hra : A ⊆ C
  · exact Or.inl hra
  right
  have hf := hu C hcF A hA
  have hsub' := hsub _ hf
  have hle := card_le_card hsub'
  have hgt : 5 < (C ∪ A).card := by
    by_contra h
    have ee : C = C ∪ A := eq_of_subset_of_card_le subset_union_left (by omega)
    exact hra (ee.symm ▸ subset_union_right)
  have hn := h6 _ hf
  have eq : C ∪ A = U := eq_of_subset_of_card_le hsub' (by omega)
  intro x hx
  obtain ⟨hxU,hxC⟩ := mem_sdiff.mp hx
  rw [← eq] at hxU
  exact (mem_union.mp hxU).resolve_left hxC

/-- No order-six member: on seven points, the five-sets' missing pairs
are linked and greatly restrict the possible triples. -/
theorem cardinalityWeighted_seven_no_six
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h6 : ∀ A ∈ F, A.card ≠ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  by_cases ht9 : T.card ≤ 9
  · exact cardinalityWeighted_seven_at_most_nine_triples F U htop hU hsub hu hshort ht9
  have tf (A : Finset V) (ha : A ∈ T) : A ∈ F ∧ A.card = 3 := mem_filter.mp ha
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < T.card by omega)
  have htp : 0 < (T.erase Y).card := by rw [card_erase_of_mem hY]; omega
  obtain ⟨Z,hZx⟩ := card_pos.mp htp
  obtain ⟨hneZ,hZ⟩ := mem_erase.mp hZx
  by_cases hex5 : ∃ C ∈ F, C.card = 5
  swap
  · exfalso
    let C := Y ∪ Z
    have hc : C ∈ F := hu Y (tf Y hY).1 Z (tf Z hZ).1
    have hc4 : C.card = 4 := by
      have hb := card_union_add_card_inter Y Z
      have hY3 := (tf Y hY).2
      have hZ3 := (tf Z hZ).2
      have hg := card_union_gt_of_same_card Y Z (hY3.trans hZ3.symm) hneZ.symm
      have hn5 : C.card ≠ 5 := fun h => hex5 ⟨C,hc,h⟩
      have hn6 := h6 C hc
      change C.card + _ = _ at hb
      change Y.card < C.card at hg
      omega
    have sub (A : Finset V) (ha : A ∈ T) : A ⊆ C ∨ A = U \ C := by
      have hf := hu A (tf A ha).1 C hc
      have huc := card_le_card (hsub _ hf)
      have hmin := card_le_card (subset_union_right (s₁ := A) (s₂ := C))
      have h3 := (tf A ha).2
      have no5 : (A ∪ C).card ≠ 5 := fun h => hex5 ⟨_,hf,h⟩
      have no6 := h6 _ hf
      by_cases he : (A ∪ C).card = 4
      · exact Or.inl ((eq_of_subset_of_card_le subset_union_right (by omega) :
          C = A ∪ C).symm ▸ subset_union_left)
      · have htop' := eq_of_subset_of_card_le (hsub _ hf) (by omega)
        have hi := card_union_add_card_inter A C
        rw [htop',hU,h3,hc4] at hi
        have hnil : A ∩ C = ∅ := card_eq_zero.mp (by omega)
        right
        apply eq_of_subset_of_card_le
        · intro x hx
          refine mem_sdiff.mpr ⟨hsub A (tf A ha).1 hx,fun hxc => ?_⟩
          have h : x ∈ A ∩ C := mem_inter.mpr ⟨hx,hxc⟩
          simp [hnil] at h
        · rw [card_sdiff_of_subset (hsub C hc),hU,hc4,h3]
    have hs : T ⊆ insert (U \ C) (C.powersetCard 3) := by
      intro A ha
      rcases sub A ha with h|h
      · exact mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨h,(tf A ha).2⟩))
      · exact mem_insert.mpr (Or.inl h)
    have hT := card_le_card hs
    have hm := card_insert_le (s := C.powersetCard 3) (U \ C)
    have hh : (C.powersetCard 3).card = 4 := by rw [card_powersetCard,hc4]; decide
    omega
  obtain ⟨C,hc,hc5⟩ := hex5
  have cU := hsub C hc
  by_cases hother : ∃ D ∈ F, D.card = 5 ∧ C ≠ D
  · exfalso
    obtain ⟨D,hd,hd5,hcd⟩ := hother
    let P := U \ C
    let Q := U \ D
    have p2 : P.card = 2 := by rw [card_sdiff_of_subset cU,hU,hc5]
    have q2 : Q.card = 2 := by rw [card_sdiff_of_subset (hsub D hd),hU,hd5]
    have hCD : C ∪ D = U := by
      have hF := hu C hc D hd
      have hle := card_le_card (hsub _ hF)
      have hgt := card_union_gt_of_same_card C D (hc5.trans hd5.symm) hcd
      have hn := h6 _ hF
      exact eq_of_subset_of_card_le (hsub _ hF) (by omega)
    have hpD : P ⊆ D := by
      intro x hx
      obtain ⟨hxu,hxc⟩ := mem_sdiff.mp hx
      rw [← hCD] at hxu
      exact (mem_union.mp hxu).resolve_left hxc
    have pq : Disjoint P Q := disjoint_left.mpr (fun x hx hq => (mem_sdiff.mp hq).2 (hpD hx))
    have pq4 : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint pq,p2,q2]
    have hj : (C ∩ D).card = 3 := by
      have z := card_union_add_card_inter C D
      rw [hCD,hU,hc5,hd5] at z
      omega
    let I := T.filter (fun A => A ⊆ C ∧ A ⊆ D)
    let L := T.filter (fun A => ¬ A ⊆ C)
    let R := T.filter (fun A => ¬ A ⊆ D)
    have cap (B E Pb Qb : Finset V) (hb : B ∈ F) (he : E ∈ F)
        (hb5 : B.card = 5) (he5 : E.card = 5)
        (pb : Pb = U \ B) (qb : Qb = U \ E)
        (pb2 : Pb.card = 2) (hu4 : (Pb ∪ Qb).card = 4) (j : (B ∩ E).card = 3) :
        (T.filter (fun A => ¬ A ⊆ B)).card ≤ 3 := by
      calc
        _ ≤ ((B ∩ E).powersetCard 1).card := by
          apply card_le_card_of_injOn (fun A => A \ Pb)
          · intro A ha
            obtain ⟨haT,haB⟩ := mem_filter.mp ha
            obtain ⟨haF,ha3⟩ := tf A haT
            have pbA : Pb ⊆ A := pb.symm ▸
              (five_missing_pair F U B hU hb5 hb hsub hu h6 A haF).resolve_left haB
            have ae : A ⊆ E := (five_missing_pair F U E hU he5 he hsub hu h6 A haF).resolve_right (fun h => by
              have hh : (Pb ∪ Qb).card ≤ A.card := card_le_card (union_subset pbA (qb.symm ▸ h))
              omega)
            exact mem_powersetCard.mpr ⟨fun x hx => by
              obtain ⟨hxa,hnot⟩ := mem_sdiff.mp hx
              refine mem_inter.mpr ⟨?_,ae hxa⟩
              by_contra hn
              exact hnot (pb.symm ▸ mem_sdiff.mpr ⟨hsub A haF hxa,hn⟩),by
              rw [card_sdiff_of_subset pbA,ha3,pb2]⟩
          · intro A ha X hx eq
            have pbA : Pb ⊆ A := pb.symm ▸ (five_missing_pair F U B hU hb5 hb hsub hu h6 A
              (tf A (mem_filter.mp ha).1).1).resolve_left (mem_filter.mp ha).2
            have pbX : Pb ⊆ X := pb.symm ▸ (five_missing_pair F U B hU hb5 hb hsub hu h6 X
              (tf X (mem_filter.mp hx).1).1).resolve_left (mem_filter.mp hx).2
            have e := congrArg (fun S => S ∪ Pb) eq
            change (A \ Pb) ∪ Pb = (X \ Pb) ∪ Pb at e
            rw [sdiff_union_of_subset pbA,sdiff_union_of_subset pbX] at e
            exact e
        _ = 3 := by rw [card_powersetCard,j]; decide
    have hL : L.card ≤ 3 := cap C D P Q hc hd hc5 hd5 rfl rfl p2 pq4 hj
    have hR : R.card ≤ 3 := cap D C Q P hd hc hd5 hc5 rfl rfl q2
      (by rw [union_comm,pq4]) (by rwa [inter_comm])
    have hI : I.card ≤ 1 := by
      calc
        I.card ≤ ((C ∩ D).powersetCard 3).card := card_le_card (fun A ha => by
          obtain ⟨haT,hac,had⟩ := mem_filter.mp ha
          exact mem_powersetCard.mpr ⟨subset_inter hac had,(tf A haT).2⟩)
        _ = 1 := by rw [card_powersetCard,hj]; decide
    have hcov : T ⊆ L ∪ R ∪ I := by
      intro A ha
      by_cases hx : A ⊆ C <;> by_cases hy : A ⊆ D <;> simp [L,R,I,ha,hx,hy]
    have hT := card_le_card hcov
    have a := card_union_le L R
    have b := card_union_le (L ∪ R) I
    omega
  have unique5 (A : Finset V) (ha : A ∈ F) (h5 : A.card = 5) : A = C := by
    by_contra hn
    exact hother ⟨A,ha,h5,Ne.symm hn⟩
  let P := U \ C
  have hp2 : P.card = 2 := by rw [card_sdiff_of_subset cU,hU,hc5]
  have ext (A : Finset V) (ha : A ∈ F) (hout : ¬ A ⊆ C) : P ⊆ A :=
    (five_missing_pair F U C hU hc5 hc hsub hu h6 A ha).resolve_left hout
  have extRanks (A : Finset V) (ha : A ∈ F) (hout : ¬ A ⊆ C) :
      A.card = 3 ∨ A.card = 4 ∨ A = U := by
    have hcA := card_le_card (hsub A ha)
    have hn := h6 A ha
    have hn5 : A.card ≠ 5 := fun h => hout (unique5 A ha h ▸ Subset.rfl)
    have hne : A.Nonempty := by
      by_contra h
      exact hout (not_nonempty_iff_eq_empty.mp h ▸ empty_subset _)
    have h3 := hshort A ha hne
    by_cases h8 : A.card = 7
    · exact Or.inr (Or.inr (eq_of_subset_of_card_le (hsub A ha) (by omega)))
    · omega
  by_cases all : ∀ A ∈ F, A ≠ U → A ⊆ C
  · exact cardinalityWeighted_seven_of_five_container F U C htop hU hc5 cU hshort all
  exfalso
  have outside : ∃ A ∈ F, A ≠ U ∧ ¬ A ⊆ C := by
    by_contra h
    exact all (fun A ha hAU => by
      by_contra hh
      exact h ⟨A,ha,hAU,hh⟩)
  obtain ⟨B,hb,hbU,hbC⟩ := outside
  let T0 := T.filter (fun A => A ⊆ C)
  let T1 := T.filter (fun A => ¬ A ⊆ C)
  have hT0 : T0.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA X hX
    have inside (A : Finset V) (hA : A ∈ T0) : A = U \ B := by
      obtain ⟨haT,haC⟩ := mem_filter.mp hA
      obtain ⟨haF,ha3⟩ := tf A haT
      have hd : Disjoint A P := disjoint_left.mpr (fun x hx hP => (mem_sdiff.mp hP).2 (haC hx))
      have h5 : (A ∪ P).card = 5 := by rw [card_union_of_disjoint hd,ha3,hp2]
      have hmin := card_le_card (show A ∪ P ⊆ A ∪ B from
        union_subset subset_union_left ((ext B hb hbC).trans subset_union_right))
      have hF := hu A haF B hb
      have hnC : ¬ A ∪ B ⊆ C := fun h => hbC (subset_union_right.trans h)
      have hU' : A ∪ B = U := by
        rcases extRanks (A ∪ B) hF hnC with h|h|h <;> omega
      have b4 : B.card ≤ 4 := by
        rcases extRanks B hb hbC with h|h|h
        · omega
        · omega
        · exact (hbU h).elim
      have jj := card_union_add_card_inter A B
      rw [hU',hU,ha3] at jj
      have hnil : A ∩ B = ∅ := card_eq_zero.mp (by omega)
      apply eq_of_subset_of_card_le
      · intro x hx
        refine mem_sdiff.mpr ⟨hsub A haF hx,fun hxB => ?_⟩
        have h : x ∈ A ∩ B := mem_inter.mpr ⟨hx,hxB⟩
        simp [hnil] at h
      · rw [card_sdiff_of_subset (hsub B hb),hU,ha3]
        omega
    exact (inside A hA).trans (inside X hX).symm
  let E4 := F.filter (fun A => A.card = 4 ∧ ¬ A ⊆ C)
  have e4 : E4.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA X hX
    obtain ⟨ha,ha4,haC⟩ := mem_filter.mp hA
    obtain ⟨hx,hx4,hxC⟩ := mem_filter.mp hX
    by_contra hneq
    have hJ := card_union_add_card_inter A X
    have hmin := card_union_gt_of_same_card A X (ha4.trans hx4.symm) hneq
    have hP := card_le_card (subset_inter (ext A ha haC) (ext X hx hxC))
    rw [hp2] at hP
    have hnC : ¬ A ∪ X ⊆ C := fun h => haC (subset_union_left.trans h)
    rcases extRanks (A ∪ X) (hu A ha X hx) hnC with h|h|h
    · omega
    · omega
    · rw [h,hU] at hJ
      omega
  have e3 : T1.card ≤ 2 := by
    by_contra hn
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < T1.card by omega)
    obtain ⟨haT,haC⟩ := mem_filter.mp hA
    obtain ⟨ha,ha3⟩ := tf A haT
    have map (X : Finset V) (hx : X ∈ T1.erase A) :
        A ∪ X ∈ E4 ∧ X = P ∪ ((A ∪ X) \ A) := by
      obtain ⟨hne,hX⟩ := mem_erase.mp hx
      obtain ⟨hxT,hxC⟩ := mem_filter.mp hX
      obtain ⟨hx,hx3⟩ := tf X hxT
      have hp := card_le_card (subset_inter (ext A ha haC) (ext X hx hxC))
      rw [hp2] at hp
      have hgt := card_union_gt_of_same_card A X (ha3.trans hx3.symm) hne.symm
      have hj := card_union_add_card_inter A X
      have heP : P = A ∩ X :=
        eq_of_subset_of_card_le (subset_inter (ext A ha haC) (ext X hx hxC)) (by omega)
      refine ⟨mem_filter.mpr ⟨hu A ha X hx,by omega,fun h => haC (subset_union_left.trans h)⟩,?_⟩
      ext x
      rw [heP]
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    have hh : (T1.erase A).card ≤ E4.card := by
      apply card_le_card_of_injOn (fun X => A ∪ X)
      · exact fun X hx => (map X hx).1
      · intro X hx Y hy h
        change A ∪ X = A ∪ Y at h
        exact (map X hx).2.trans (h.symm ▸ (map Y hy).2.symm)
    rw [card_erase_of_mem hA] at hh
    omega
  have split := card_filter_add_card_filter_not (s := T) (fun A => A ⊆ C)
  change T0.card + T1.card = T.card at split
  omega

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Around a fixed triple, a partner that witnesses a four-union is
encoded by two points in the anchor and one outside. A fixed six-union
has only one disjoint partner, present only if the anchor lies inside. -/
theorem tripleFamily_anchor_bound (T : Finset (Finset V)) (W A C : Finset V)
    (ha : A ∈ T) (hc : C.card = 6)
    (ht : ∀ X ∈ T, X ⊆ W ∧ X.card = 3)
    (hu : ∀ X ∈ T, X ≠ A → (A ∪ X).card = 4 ∨ A ∪ X = C) :
    T.card ≤ 1 + 3*(W.card - 3) + (if A ⊆ C then 1 else 0) := by
  classical
  let T4 := T.filter (fun X => (A ∪ X).card = 4)
  let Extra : Finset (Finset V) := if A ⊆ C then {C \ A} else ∅
  have ha3 := (ht A ha).2
  have h4 : T4.card ≤ 3*(W.card - 3) := by
    calc
      _ ≤ ((A.powersetCard 2) ×ˢ ((W \ A).powersetCard 1)).card := by
        apply card_le_card_of_injOn (fun X => (A ∩ X,X \ A))
        · intro X hX
          obtain ⟨hx,h4⟩ := mem_filter.mp hX
          have hX3 := (ht X hx).2
          have hAX := card_union_add_card_inter A X
          have hXd := card_sdiff_add_card_inter X A
          rw [inter_comm X A] at hXd
          have hi2 : (A ∩ X).card = 2 := by omega
          have hd1 : (X \ A).card = 1 := by omega
          exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi2⟩,
            mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (ht X hx).1,hd1⟩⟩
        · intro X _ Y _ h
          have hi := congrArg Prod.fst h
          have hd := congrArg Prod.snd h
          change A ∩ X = A ∩ Y at hi
          change X \ A = Y \ A at hd
          ext x
          by_cases hx : x ∈ A
          · have e := congrArg (fun Z : Finset V => x ∈ Z) hi
            simpa [mem_inter,hx] using iff_of_eq e
          · have e := congrArg (fun Z : Finset V => x ∈ Z) hd
            simpa [mem_sdiff,hx] using iff_of_eq e
      _ = _ := by
        rw [card_product,card_powersetCard,card_powersetCard,ha3,
          card_sdiff_of_subset (ht A ha).1,ha3]
        simp [Nat.choose_one_right,Nat.choose]
  have hExtra : Extra.card = if A ⊆ C then 1 else 0 := by
    dsimp only [Extra]
    split <;> simp
  have cov : T ⊆ insert A (T4 ∪ Extra) := by
    intro X hx
    by_cases ex : X = A
    · exact mem_insert.mpr (Or.inl ex)
    · rcases hu X hx ex with h|h
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩))))
      · have hint := card_union_add_card_inter A X
        have h3 := (ht X hx).2
        rw [h,hc,ha3,h3] at hint
        have hnil : A ∩ X = ∅ := card_eq_zero.mp (by omega)
        have hAC : A ⊆ C := h ▸ subset_union_left
        have he : X = C \ A := by
          apply eq_of_subset_of_card_le
          · intro x hx
            refine mem_sdiff.mpr ⟨(show X ⊆ C from h ▸ subset_union_right) hx,fun hA => ?_⟩
            have h' : x ∈ A ∩ X := mem_inter.mpr ⟨hA,hx⟩
            simp [hnil] at h'
          · rw [card_sdiff_of_subset hAC,hc,ha3,h3]
        exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (by simp [Extra,hAC,he]))))
  have hT := card_le_card cov
  have hI := card_insert_le (s := T4 ∪ Extra) A
  have hP := card_union_le T4 Extra
  omega

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A rank-count bound for the remaining seven-element families:
a failure with at most 17 triples must have one six-set, no five-set,
and at least 13 triples. -/
theorem cardinalityWeighted_seven_seventeen_residual
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 17)
    (hres : (F.filter (fun A => A.card = 6)).card = 1 →
      (F.filter (fun A => A.card = 5)).card = 0 →
      13 ≤ (F.filter (fun A => A.card = 3)).card → False) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_contra hfail
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let Z := F.filter (fun A => A.card = 0)
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  have ht17 : T.card ≤ 17 := hT
  have tFacts (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have total : (∑ A ∈ F, w A) ≤ -7 := by
    have hk (k : V) (_ : k ∈ U) : score F k ≤ -1 := by
      have h : score F k < 0 := lt_of_not_ge (fun hh => hfail ⟨k,(score_nonneg_iff F k).1 hh⟩)
      omega
    have hh := sum_le_sum hk
    simp only [sum_const,nsmul_eq_mul,hU] at hh
    have j : (∑ k ∈ U, score F k) ≤ -7 := by omega
    simpa only [score,sum_comm (s := U) (t := F)] using j
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have ranks (A : Finset V) (ha : A ∈ F) :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by
    have hle := card_le_card (hsub A ha)
    by_cases hn : A.Nonempty
    · have := hshort A ha hn
      omega
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
  have wEq (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 49 else 0) + (if A.card = 0 then -7 else 0) +
      (if A.card = 3 then -7 else 0) + (if A.card = 4 then 1 else 0) +
      (if A.card = 5 then 13 else 0) + (if A.card = 6 then 29 else 0) := by
    have he : A = U ↔ A.card = 7 := by
      constructor
      · rintro rfl
        exact hU
      · intro e
        exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases ranks A ha with r|r|r|r|r|r <;> rw [r] <;> decide
  rw [sum_congr rfl wEq] at total
  simp only [sum_add_distrib,← sum_filter,one,sum_const,nsmul_eq_mul] at total
  change (1 : ℤ)*49 + (Z.card : ℤ)*(-7) + (T.card : ℤ)*(-7) +
    (D.card : ℤ)*1 + (R.card : ℤ)*13 + (S.card : ℤ)*29 ≤ -7 at total
  have budget : 49 + D.card + 13*R.card + 29*S.card ≤ 7*T.card := by omega
  by_cases hz6 : ∀ A ∈ F, A.card ≠ 6
  · exact hfail (cardinalityWeighted_seven_no_six F U htop hU hsub hu hshort hz6)
  have s1 : 1 ≤ S.card := by
    by_contra hh
    have he : S = ∅ := card_eq_zero.mp (by omega)
    apply hz6
    intro A ha he6
    have mem : A ∈ S := mem_filter.mpr ⟨ha,he6⟩
    simp [he] at mem
  have unionRange (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card = 4 ∨ (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 := by
    have ha3 := (tFacts A ha).2
    have hb3 := (tFacts B hb).2
    have hgt := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne
    have hJ := card_union_add_card_inter A B
    omega
  let P := mixedPairs T T
  have hpL := mixedPairs_lower T T U 3 3 tFacts tFacts
  rw [hU] at hpL
  norm_num [Nat.choose] at hpL
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  have prop (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 4 ∨ (p.1 ∪ p.2).card = 5 ∨ (p.1 ∪ p.2).card = 6) := by
    obtain ⟨hh,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    have hne : p.1 ≠ p.2 := fun e => hn (e ▸ Subset.rfl)
    exact ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,unionRange _ ha _ hb hne⟩
  have each (A : Finset V) (_ : A ∈ F) : cnt A ≤
      (if A.card = 4 then 12 else 0) + (if A.card = 5 then 30 else 0) + (if A.card = 6 then 20 else 0) := by
    have fiber := properPairs_fiber_le T U A 3 (fun X hX => (tFacts X hX).2)
    have inclusion : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
        (properPairs T U).filter (fun p => p.1 ∪ p.2 = A) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hm,hn⟩ := mem_filter.mp hp
      have hh := (prop p hp).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun e => hn (e ▸ Subset.rfl),?_⟩,he⟩
      intro e
      rw [e,hU] at hh
      omega
    have b := (card_le_card inclusion).trans fiber
    change cnt A ≤ _ at b
    by_cases hA4 : A.card = 4
    · rw [hA4] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    by_cases hA5 : A.card = 5
    · rw [hA5] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    by_cases hA6 : A.card = 6
    · rw [hA6] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    have hz' : cnt A = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp'
      obtain ⟨hp',he⟩ := mem_filter.mp hp'
      have hh := (prop p hp').2
      rw [he] at hh
      exact hh.elim hA4 (fun h => h.elim hA5 hA6)
    rw [hz']
    exact Nat.zero_le _
  have sums := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib] at sums
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at sums
  change (∑ A ∈ F, cnt A) ≤ D.card*12 + R.card*30 + S.card*20 at sums
  have eq : P.card = ∑ A ∈ F, cnt A := card_eq_sum_card_fiberwise (fun p hp => (prop p hp).1)
  rw [← eq] at sums
  have pp : T.card*T.card ≤ D.card*12 + R.card*30 + S.card*20 + T.card :=
    hpL.trans (Nat.add_le_add_right sums _)
  have bI : (49 : ℤ) + (D.card : ℤ) + 13*(R.card : ℤ) + 29*(S.card : ℤ) ≤
    7*(T.card : ℤ) := by exact_mod_cast budget
  have pI : (T.card : ℤ)*(T.card : ℤ) ≤ (D.card : ℤ)*12 + (R.card : ℤ)*30 +
      (S.card : ℤ)*20 + (T.card : ℤ) := by exact_mod_cast pp
  have strong : (T.card : ℤ)*(T.card : ℤ) + 588 + 126*(R.card : ℤ) + 328*(S.card : ℤ) ≤
      85*(T.card : ℤ) := by nlinarith only [bI,pI]
  have t : (T.card : ℤ) ≤ 17 := by exact_mod_cast ht17
  have nnR : 0 ≤ (R.card : ℤ) := by positivity
  have sI : (1 : ℤ) ≤ S.card := by exact_mod_cast s1
  have p17 := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ (68 : ℤ) - T.card by omega)
  have eqS : S.card = 1 := by
    by_contra nn
    have ss : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    nlinarith only [strong,p17,ss,nnR]
  have r1 : R.card ≤ 1 := by
    by_contra nn
    have rr : (2 : ℤ) ≤ R.card := by exact_mod_cast (show 2 ≤ R.card by omega)
    nlinarith only [strong,p17,sI,rr]
  obtain ⟨C,hSC⟩ := card_eq_one.mp eqS
  have hcS : C ∈ S := by simp [hSC]
  have hc6 := (mem_filter.mp hcS).2
  by_cases hr : R.card = 0
  · apply hres eqS hr
    by_contra h
    change ¬ 13 ≤ T.card at h
    have ht12 : (T.card : ℤ) ≤ 12 := by exact_mod_cast (show T.card ≤ 12 by omega)
    have h12 := mul_nonneg (sub_nonneg.mpr ht12) (show 0 ≤ (73 : ℤ) - T.card by omega)
    nlinarith only [strong,h12,sI,nnR]
  have er : R.card = 1 := by omega
  have rI : (1 : ℤ) ≤ R.card := by exact_mod_cast (show 1 ≤ R.card by omega)
  have t15 : 15 ≤ T.card := by
    by_contra h
    have ht14 : (T.card : ℤ) ≤ 14 := by exact_mod_cast (show T.card ≤ 14 by omega)
    have h14 := mul_nonneg (sub_nonneg.mpr ht14) (show 0 ≤ (71 : ℤ) - T.card by omega)
    nlinarith only [strong,h14,sI,rI]
  obtain ⟨B,hRB⟩ := card_eq_one.mp er
  have hbR : B ∈ R := by simp [hRB]
  have hb5 := (mem_filter.mp hbR).2
  have out : ∃ A ∈ T, ¬ A ⊆ B := by
    by_contra h
    have hcov : T ⊆ B.powersetCard 3 := fun A ha => mem_powersetCard.mpr
      ⟨by by_contra hn; exact h ⟨A,ha,hn⟩,(tFacts A ha).2⟩
    have hcap := card_le_card hcov
    have hh : (B.powersetCard 3).card = 10 := by rw [card_powersetCard,hb5]; decide
    omega
  obtain ⟨A,ha,haB⟩ := out
  have hh := tripleFamily_anchor_bound T U A C ha hc6 tFacts (by
    intro X hx hne
    have hf := hu A (mem_filter.mp ha).1 X (mem_filter.mp hx).1
    rcases unionRange A ha X hx hne.symm with h|h|h
    · exact Or.inl h
    · have hR : A ∪ X ∈ R := mem_filter.mpr ⟨hf,h⟩
      rw [hRB,mem_singleton] at hR
      exact (haB (hR ▸ subset_union_left)).elim
    · have hS : A ∪ X ∈ S := mem_filter.mpr ⟨hf,h⟩
      exact Or.inr (by simpa [hSC] using hS))
  rw [hU] at hh
  by_cases hAC : A ⊆ C <;> simp [hAC] at hh <;> omega

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Rank-four neighbors of a fixed triple share either the inside pair
or the outside singleton when no two triples can union to five points. -/
theorem fourUnion_neighbors_le_four (T : Finset (Finset V)) (U A : Finset V)
    (hU : U.card = 7) (ha : A ∈ T)
    (ht : ∀ X ∈ T, X ⊆ U ∧ X.card = 3)
    (hf : ∀ X ∈ T, ∀ Y ∈ T, (X ∪ Y).card ≠ 5) :
    (T.filter (fun X => (A ∪ X).card = 4)).card ≤ 4 := by
  classical
  let G := T.filter (fun X => (A ∪ X).card = 4)
  change G.card ≤ 4
  have ha3 := (ht A ha).2
  have hSize (X : Finset V) (hx : X ∈ G) : (A ∩ X).card = 2 ∧ (X \ A).card = 1 := by
    obtain ⟨hx,h4⟩ := mem_filter.mp hx
    have hc := (ht X hx).2
    have hj := card_union_add_card_inter A X
    have hk := card_sdiff_add_card_inter X A
    rw [inter_comm X A] at hk
    omega
  have recover (X Y : Finset V) (hi : A ∩ X = A ∩ Y) (ho : X \ A = Y \ A) : X = Y := by
    ext x
    by_cases hx : x ∈ A
    · have e := congrArg (fun S : Finset V => x ∈ S) hi
      simpa [mem_inter,hx] using iff_of_eq e
    · have e := congrArg (fun S : Finset V => x ∈ S) ho
      simpa [mem_sdiff,hx] using iff_of_eq e
  have same (X : Finset V) (hx : X ∈ G) (Y : Finset V) (hy : Y ∈ G) :
      A ∩ X = A ∩ Y ∨ X \ A = Y \ A := by
    by_contra no
    have ii : A ∩ X ≠ A ∩ Y := fun h => no (Or.inl h)
    have oo : X \ A ≠ Y \ A := fun h => no (Or.inr h)
    obtain ⟨hx2,hx1⟩ := hSize X hx
    obtain ⟨hy2,hy1⟩ := hSize Y hy
    have hxT := (mem_filter.mp hx).1
    have hyT := (mem_filter.mp hy).1
    have part := card_union_add_card_inter (A ∩ X) (A ∩ Y)
    have sub : (A ∩ X) ∪ (A ∩ Y) ⊆ A :=
      union_subset inter_subset_left inter_subset_left
    have sb := card_le_card sub
    have j0 : 1 ≤ ((A ∩ X) ∩ (A ∩ Y)).card := by omega
    have j1 : ((A ∩ X) ∩ (A ∩ Y)).card ≤ 1 := by
      by_contra h
      have ex : (A ∩ X) ∩ (A ∩ Y) = A ∩ X :=
        eq_of_subset_of_card_le inter_subset_left (by omega)
      have ey : (A ∩ X) ∩ (A ∩ Y) = A ∩ Y :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ii (ex.symm.trans ey)
    have outer : (X ∩ Y) \ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx'
      obtain ⟨hxy,hxa⟩ := mem_sdiff.mp hx'
      obtain ⟨hxx,hxy⟩ := mem_inter.mp hxy
      have xe : ({x} : Finset V) = X \ A := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxx,hxa⟩)) (by rw [hx1,card_singleton])
      have ye : ({x} : Finset V) = Y \ A := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxy,hxa⟩)) (by rw [hy1,card_singleton])
      exact oo (xe.symm.trans ye)
    have eqInt : (X ∩ Y) ∩ A = (A ∩ X) ∩ (A ∩ Y) := by
      ext x
      simp only [mem_inter]
      tauto
    have hh := card_sdiff_add_card_inter (X ∩ Y) A
    rw [outer,card_empty,eqInt] at hh
    have hxy := card_union_add_card_inter X Y
    have hx3 := (ht X hxT).2
    have hy3 := (ht Y hyT).2
    exact hf X hxT Y hyT (by omega)
  by_cases all : ∀ X ∈ G, ∀ Y ∈ G, A ∩ X = A ∩ Y
  · have hcap : G.card ≤ ((U \ A).powersetCard 1).card := by
      apply card_le_card_of_injOn (fun X => X \ A)
      · intro X hx
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (ht X (mem_filter.mp hx).1).1,
          (hSize X hx).2⟩
      · intro X hx Y hy h
        exact recover X Y (all X hx Y hy) h
    rw [card_powersetCard,card_sdiff_of_subset (ht A ha).1,hU,ha3] at hcap
    exact hcap.trans (by decide)
  push Not at all
  obtain ⟨X,hx,Y,hy,hne⟩ := all
  have hxy := (same X hx Y hy).resolve_left hne
  have allOut (Z : Finset V) (hz : Z ∈ G) : Z \ A = X \ A := by
    by_contra h
    have zx := (same Z hz X hx).resolve_right h
    have zy := (same Z hz Y hy).resolve_right (fun eq => h (eq.trans hxy.symm))
    exact hne (zx.symm.trans zy)
  have hcap : G.card ≤ (A.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun X => A ∩ X)
    · intro Z hz
      exact mem_powersetCard.mpr ⟨inter_subset_left,(hSize Z hz).1⟩
    · intro Z hz W hw h
      exact recover Z W h ((allOut Z hz).trans (allOut W hw).symm)
  rw [card_powersetCard,ha3] at hcap
  exact hcap.trans (by decide)

/-- Finite order-seven theorem through seventeen triples, using the
negative score budget and the geometry of the last rank profile. -/
theorem cardinalityWeighted_seven_at_most_seventeen_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 17) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  apply cardinalityWeighted_seven_seventeen_residual F U htop hU hsub hu hshort hT
  intro s1 r0 t13
  let T := F.filter (fun A => A.card = 3)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  change 13 ≤ T.card at t13
  have tf (A : Finset V) (ha : A ∈ T) : A ∈ F ∧ A.card = 3 := mem_filter.mp ha
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨C,hs⟩ := card_eq_one.mp s1
  change S = {C} at hs
  have hcS : C ∈ S := by simp [hs]
  have hc6 := (mem_filter.mp hcS).2
  let G := T.filter (fun X => (A ∪ X).card = 4)
  have no5 (X : Finset V) (hx : X ∈ F) : X.card ≠ 5 := by
    intro hh
    have hp : X ∈ R := mem_filter.mpr ⟨hx,hh⟩
    have he : R = ∅ := card_eq_zero.mp r0
    simp [he] at hp
  have hG : G.card ≤ 4 :=
    fourUnion_neighbors_le_four T U A hU ha (fun X hx => ⟨hsub X (tf X hx).1,(tf X hx).2⟩)
      (fun X hx Y hy => no5 _ (hu X (tf X hx).1 Y (tf Y hy).1))
  have cov : T ⊆ insert A (insert (C \ A) G) := by
    intro X hx
    by_cases he : X = A
    · exact mem_insert.mpr (Or.inl he)
    have hf := hu A (tf A ha).1 X (tf X hx).1
    have ha3 := (tf A ha).2
    have hx3 := (tf X hx).2
    have hj := card_union_add_card_inter A X
    have hh := card_union_gt_of_same_card A X (ha3.trans hx3.symm) (fun e => he e.symm)
    have no := no5 _ hf
    rcases (show (A ∪ X).card = 4 ∨ (A ∪ X).card = 6 by omega) with j|j
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx,j⟩))))
    · have hm : A ∪ X ∈ S := mem_filter.mpr ⟨hf,j⟩
      rw [hs,mem_singleton] at hm
      have hnil : A ∩ X = ∅ := card_eq_zero.mp (by omega)
      have hAC : A ⊆ C := hm ▸ subset_union_left
      have hxC : X ⊆ C := hm ▸ subset_union_right
      have eq : X = C \ A := by
        apply eq_of_subset_of_card_le
        · intro x hX
          refine mem_sdiff.mpr ⟨hxC hX,fun hA => ?_⟩
          have h : x ∈ A ∩ X := mem_inter.mpr ⟨hA,hX⟩
          simp [hnil] at h
        · rw [card_sdiff_of_subset hAC,hc6,ha3,hx3]
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl eq)))
  have hc := card_le_card cov
  have h₁ := card_insert_le (s := G) (C \ A)
  have h₂ := card_insert_le (s := insert (C \ A) G) A
  omega

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem four_partners (T : Finset (Finset V)) (W A : Finset V)
    (ha : A ∈ T) (ht : ∀ X ∈ T, X ⊆ W ∧ X.card = 3) :
    (T.filter (fun X => (A ∪ X).card = 4)).card ≤ 3*(W.card - 3) := by
  classical
  have ha3 := (ht A ha).2
  calc
    _ ≤ ((A.powersetCard 2) ×ˢ ((W \ A).powersetCard 1)).card := by
      apply card_le_card_of_injOn (fun X => (A ∩ X,X \ A))
      · intro X hX
        obtain ⟨hx,h4⟩ := mem_filter.mp hX
        have hX3 := (ht X hx).2
        have hAX := card_union_add_card_inter A X
        have hXd := card_sdiff_add_card_inter X A
        rw [inter_comm X A] at hXd
        have hi2 : (A ∩ X).card = 2 := by omega
        have hd1 : (X \ A).card = 1 := by omega
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi2⟩,
          mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (ht X hx).1,hd1⟩⟩
      · intro X _ Y _ h
        have hi := congrArg Prod.fst h
        have hd := congrArg Prod.snd h
        change A ∩ X = A ∩ Y at hi
        change X \ A = Y \ A at hd
        ext x
        by_cases hx : x ∈ A
        · have e := congrArg (fun Z : Finset V => x ∈ Z) hi
          simpa [mem_inter,hx] using iff_of_eq e
        · have e := congrArg (fun Z : Finset V => x ∈ Z) hd
          simpa [mem_sdiff,hx] using iff_of_eq e
    _ = _ := by
      rw [card_product,card_powersetCard,card_powersetCard,ha3,
        card_sdiff_of_subset (ht A ha).1,ha3]
      simp [Nat.choose_one_right,Nat.choose]

/-- Each anchor's rank-five partners are counted with their union and
one shared point. Rank-six partners are uniquely determined by their union. -/
theorem tripleFamily_multirank_anchor (T R S : Finset (Finset V)) (U A : Finset V)
    (hU : U.card = 7) (ha : A ∈ T)
    (ht : ∀ X ∈ T, X ⊆ U ∧ X.card = 3)
    (hr : ∀ C ∈ R, C.card = 5) (hs : ∀ C ∈ S, C.card = 6)
    (hu : ∀ X ∈ T, X ≠ A → (A ∪ X).card = 4 ∨ A ∪ X ∈ R ∨ A ∪ X ∈ S) :
    T.card ≤ 13 + S.card + 3 * (R.filter (fun C => A ⊆ C)).card := by
  classical
  let T4 := T.filter (fun X => (A ∪ X).card = 4)
  let T5 := T.filter (fun X => A ∪ X ∈ R)
  let T6 := T.filter (fun X => A ∪ X ∈ S)
  let RA := R.filter (fun C => A ⊆ C)
  have ha3 := (ht A ha).2
  have h4 : T4.card ≤ 12 := by
    have := four_partners T U A ha ht
    simpa [T4,hU] using this
  have h5 : T5.card ≤ 3 * RA.card := by
    calc
      T5.card ≤ (RA ×ˢ (A.powersetCard 1)).card := by
        apply card_le_card_of_injOn (fun X => (A ∪ X,A ∩ X))
        · intro X hx
          obtain ⟨hxT,hxR⟩ := mem_filter.mp hx
          have j := card_union_add_card_inter A X
          have hA1 : (A ∩ X).card = 1 := by rw [hr _ hxR,ha3,(ht X hxT).2] at j; omega
          exact mem_product.mpr ⟨mem_filter.mpr ⟨hxR,subset_union_left⟩,
            mem_powersetCard.mpr ⟨inter_subset_left,hA1⟩⟩
        · intro X _ Y _ eq
          have eU := congrArg Prod.fst eq
          have eI := congrArg Prod.snd eq
          change A ∪ X = A ∪ Y at eU
          change A ∩ X = A ∩ Y at eI
          ext x
          by_cases hxa : x ∈ A
          · have e := congrArg (fun Z : Finset V => x ∈ Z) eI
            simpa [mem_inter,hxa] using iff_of_eq e
          · have e := congrArg (fun Z : Finset V => x ∈ Z) eU
            simpa [mem_union,hxa] using iff_of_eq e
      _ = _ := by
        rw [card_product,card_powersetCard,ha3]
        norm_num [Nat.choose,mul_comm]
  have h6 : T6.card ≤ S.card := by
    apply card_le_card_of_injOn (fun X => A ∪ X)
    · exact fun X hx => (mem_filter.mp hx).2
    · intro X hx Y hy hh
      have recover (Z : Finset V) (hz : Z ∈ T6) : Z = (A ∪ Z) \ A := by
        obtain ⟨hzT,hzS⟩ := mem_filter.mp hz
        have j := card_union_add_card_inter A Z
        rw [hs _ hzS,ha3,(ht Z hzT).2] at j
        have hn : A ∩ Z = ∅ := card_eq_zero.mp (by omega)
        ext x
        rw [mem_sdiff,mem_union]
        constructor
        · intro hz
          refine ⟨Or.inr hz,fun ha' => ?_⟩
          have hh : x ∈ A ∩ Z := mem_inter.mpr ⟨ha',hz⟩
          simp [hn] at hh
        · rintro ⟨h,hA⟩
          exact h.resolve_left hA
      change A ∪ X = A ∪ Y at hh
      exact (recover X hx).trans (hh.symm ▸ (recover Y hy).symm)
  have cov : T ⊆ insert A (T4 ∪ T5 ∪ T6) := by
    intro X hx
    by_cases he : X = A
    · exact mem_insert.mpr (Or.inl he)
    · rcases hu X hx he with h|h|h
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr
          (Or.inl (mem_filter.mpr ⟨hx,h⟩))))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr
          (Or.inr (mem_filter.mpr ⟨hx,h⟩))))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,h⟩))))
  have h := card_le_card cov
  have hi := card_insert_le (s := T4 ∪ T5 ∪ T6) A
  have h45 := card_union_le T4 T5
  have h456 := card_union_le (T4 ∪ T5) T6
  change T.card ≤ 13 + S.card + 3*RA.card
  omega

/-- Count the anchor inequalities over all triples. Each five-set can
contain at most ten triples, so the mean number of five-set containers
per triple is at most ten times its layer size divided by the triple count. -/
theorem tripleFamily_average_anchor (T R S : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 7)
    (ht : ∀ X ∈ T, X ⊆ U ∧ X.card = 3)
    (hr : ∀ C ∈ R, C.card = 5) (hs : ∀ C ∈ S, C.card = 6)
    (hu : ∀ A ∈ T, ∀ X ∈ T, X ≠ A → (A ∪ X).card = 4 ∨ A ∪ X ∈ R ∨ A ∪ X ∈ S) :
    T.card*T.card ≤ (13+S.card)*T.card + 30*R.card := by
  classical
  have per (A : Finset V) (ha : A ∈ T) := tripleFamily_multirank_anchor T R S U A hU ha ht hr hs (hu A ha)
  have p := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at p
  have swap : (∑ A ∈ T, (R.filter (fun C => A ⊆ C)).card) =
      ∑ C ∈ R, (T.filter (fun A => A ⊆ C)).card := by
    have f (A : Finset V) : (R.filter (fun C => A ⊆ C)).card =
        ∑ C ∈ R, if A ⊆ C then 1 else 0 := by
      rw [← sum_filter]
      simp
    have g (C : Finset V) : (T.filter (fun A => A ⊆ C)).card =
        ∑ A ∈ T, if A ⊆ C then 1 else 0 := by
      rw [← sum_filter]
      simp
    simp only [f,g,sum_comm (s := T) (t := R)]
  have sc : (∑ C ∈ R, (T.filter (fun A => A ⊆ C)).card) ≤ R.card*10 := by
    calc
      _ ≤ ∑ _ ∈ R, 10 := by
        apply sum_le_sum
        intro C hC
        calc
          _ ≤ (C.powersetCard 3).card := card_le_card (fun A ha =>
            mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,(ht A (mem_filter.mp ha).1).2⟩)
          _ = 10 := by rw [card_powersetCard,hr C hC]; decide
      _ = _ := by simp
  change T.card*T.card ≤ T.card*(13+S.card) +
    3*(∑ A ∈ T, (R.filter (fun C => A ⊆ C)).card) at p
  rw [swap,Nat.mul_comm T.card (13+S.card)] at p
  have hm := Nat.mul_le_mul_left 3 sc
  exact p.trans (Nat.add_le_add_left (by omega) _)

end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Full analytic seven-element result once singleton and pair members
are excluded. Average the union-partner bound over all three-sets; this
eliminates all large triple layers, without an external certificate. -/
theorem cardinalityWeighted_exact_seven_no_short
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_contra hfail
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let Z := F.filter (fun A => A.card = 0)
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  have tFacts (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have total : (∑ A ∈ F, w A) ≤ -7 := by
    have hk (k : V) (_ : k ∈ U) : score F k ≤ -1 := by
      have h : score F k < 0 := lt_of_not_ge (fun hh => hfail ⟨k,(score_nonneg_iff F k).1 hh⟩)
      omega
    have hh := sum_le_sum hk
    simp only [sum_const,nsmul_eq_mul,hU] at hh
    have j : (∑ k ∈ U, score F k) ≤ -7 := by omega
    simpa only [score,sum_comm (s := U) (t := F)] using j
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have ranks (A : Finset V) (ha : A ∈ F) :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by
    have hle := card_le_card (hsub A ha)
    by_cases hn : A.Nonempty
    · have := hshort A ha hn
      omega
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
  have wEq (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 49 else 0) + (if A.card = 0 then -7 else 0) +
      (if A.card = 3 then -7 else 0) + (if A.card = 4 then 1 else 0) +
      (if A.card = 5 then 13 else 0) + (if A.card = 6 then 29 else 0) := by
    have he : A = U ↔ A.card = 7 := by
      constructor
      · rintro rfl
        exact hU
      · intro e
        exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases ranks A ha with r|r|r|r|r|r <;> rw [r] <;> decide
  rw [sum_congr rfl wEq] at total
  simp only [sum_add_distrib,← sum_filter,one,sum_const,nsmul_eq_mul] at total
  change (1 : ℤ)*49 + (Z.card : ℤ)*(-7) + (T.card : ℤ)*(-7) +
    (D.card : ℤ)*1 + (R.card : ℤ)*13 + (S.card : ℤ)*29 ≤ -7 at total
  have budget : 49 + D.card + 13*R.card + 29*S.card ≤ 7*T.card := by omega
  by_cases hz6 : ∀ A ∈ F, A.card ≠ 6
  · exact hfail (cardinalityWeighted_seven_no_six F U htop hU hsub hu hshort hz6)
  have s1 : 1 ≤ S.card := by
    by_contra hh
    have he : S = ∅ := card_eq_zero.mp (by omega)
    apply hz6
    intro A ha he6
    have mem : A ∈ S := mem_filter.mpr ⟨ha,he6⟩
    simp [he] at mem
  have unionRange (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card = 4 ∨ (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 := by
    have ha3 := (tFacts A ha).2
    have hb3 := (tFacts B hb).2
    have hgt := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne
    have hJ := card_union_add_card_inter A B
    omega
  let P := mixedPairs T T
  have hpL := mixedPairs_lower T T U 3 3 tFacts tFacts
  rw [hU] at hpL
  norm_num [Nat.choose] at hpL
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  have prop (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 4 ∨ (p.1 ∪ p.2).card = 5 ∨ (p.1 ∪ p.2).card = 6) := by
    obtain ⟨hh,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    have hne : p.1 ≠ p.2 := fun e => hn (e ▸ Subset.rfl)
    exact ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,unionRange _ ha _ hb hne⟩
  have each (A : Finset V) (_ : A ∈ F) : cnt A ≤
      (if A.card = 4 then 12 else 0) + (if A.card = 5 then 30 else 0) + (if A.card = 6 then 20 else 0) := by
    have fiber := properPairs_fiber_le T U A 3 (fun X hX => (tFacts X hX).2)
    have inclusion : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
        (properPairs T U).filter (fun p => p.1 ∪ p.2 = A) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hm,hn⟩ := mem_filter.mp hp
      have hh := (prop p hp).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun e => hn (e ▸ Subset.rfl),?_⟩,he⟩
      intro e
      rw [e,hU] at hh
      omega
    have b := (card_le_card inclusion).trans fiber
    change cnt A ≤ _ at b
    by_cases hA4 : A.card = 4
    · rw [hA4] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    by_cases hA5 : A.card = 5
    · rw [hA5] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    by_cases hA6 : A.card = 6
    · rw [hA6] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    have hz' : cnt A = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp'
      obtain ⟨hp',he⟩ := mem_filter.mp hp'
      have hh := (prop p hp').2
      rw [he] at hh
      exact hh.elim hA4 (fun h => h.elim hA5 hA6)
    rw [hz']
    exact Nat.zero_le _
  have sums := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib] at sums
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at sums
  change (∑ A ∈ F, cnt A) ≤ D.card*12 + R.card*30 + S.card*20 at sums
  have eq : P.card = ∑ A ∈ F, cnt A := card_eq_sum_card_fiberwise (fun p hp => (prop p hp).1)
  rw [← eq] at sums
  have pp : T.card*T.card ≤ D.card*12 + R.card*30 + S.card*20 + T.card :=
    hpL.trans (Nat.add_le_add_right sums _)
  have bI : (49 : ℤ) + (D.card : ℤ) + 13*(R.card : ℤ) + 29*(S.card : ℤ) ≤
    7*(T.card : ℤ) := by exact_mod_cast budget
  have pI : (T.card : ℤ)*(T.card : ℤ) ≤ (D.card : ℤ)*12 + (R.card : ℤ)*30 +
      (S.card : ℤ)*20 + (T.card : ℤ) := by exact_mod_cast pp
  have strong : (T.card : ℤ)*(T.card : ℤ) + 588 + 126*(R.card : ℤ) + 328*(S.card : ℤ) ≤
      85*(T.card : ℤ) := by nlinarith only [bI,pI]
  have t35 : T.card ≤ 35 := by
    calc
      _ ≤ (U.powersetCard 3).card := card_le_card (fun A ha => mem_powersetCard.mpr (tFacts A ha))
      _ = 35 := by rw [card_powersetCard,hU]; decide
  have avg := tripleFamily_average_anchor T R S U hU tFacts
    (fun A ha => (mem_filter.mp ha).2) (fun A ha => (mem_filter.mp ha).2) (by
      intro A ha X hx hne
      have hf := hu A (mem_filter.mp ha).1 X (mem_filter.mp hx).1
      rcases unionRange A ha X hx hne.symm with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hf,h⟩))
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨hf,h⟩)))
  have avgI : (T.card : ℤ)*(T.card : ℤ) ≤ (13+(S.card : ℤ))*(T.card : ℤ) + 30*(R.card : ℤ) := by
    exact_mod_cast avg
  have tI : (T.card : ℤ) ≤ 35 := by exact_mod_cast t35
  have qI : (0 : ℤ) ≤ D.card := by positivity
  have eqS : S.card = 1 := by
    by_contra hh
    have s2 : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    have prod := mul_nonneg (sub_nonneg.mpr s2) (show 0 ≤ (870 : ℤ)-13*(T.card : ℤ) by omega)
    nlinarith only [avgI,bI,qI,prod,sq_nonneg (26*(T.card : ℤ)-405)]
  have seq : (S.card : ℤ) = 1 := by exact_mod_cast eqS
  rw [seq] at avgI strong
  have ht17 : T.card ≤ 17 := by
    by_contra h
    have t18 : (18 : ℤ) ≤ T.card := by exact_mod_cast (show 18 ≤ T.card by omega)
    have prod := mul_nonneg (sub_nonneg.mpr t18) (show 0 ≤ (T.card : ℤ)-10 by omega)
    nlinarith only [strong,avgI,prod,t18]
  exact hfail (cardinalityWeighted_seven_at_most_seventeen_triples F U htop hU hsub hu hshort ht17)


/-- The cardinality-weighted union-closed conjecture on at most seven elements. -/
theorem cardinalityWeighted_seven (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h6 : (F.biUnion id).card ≤ 6
  · exact cardinalityWeighted_six F hne hu h6
  have h7 : (F.biUnion id).card = 7 := by omega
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
  apply cardinalityWeighted_exact_seven_no_short F _ htop h7 hsub hu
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
  intro n F hn hcover hu _ hclass
  rcases hclass with hsmall | ⟨A,hA,hA2⟩
  · let j : Fin n := ⟨0,hn⟩
    obtain ⟨A,hAF,hjA⟩ := hcover j
    have hne : ∃ B ∈ F, B.Nonempty := ⟨A,hAF,⟨j,hjA⟩⟩
    have hU : F.biUnion id = univ := by
      ext i
      simp only [mem_biUnion,id_eq,mem_univ,iff_true]
      exact hcover i
    apply UnionClosedBoundary.cardinalityWeighted_seven F hne hu
    simpa [hU] using hsmall
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hA2
    exact UnionClosedBoundary.cardinalityWeighted_of_pair F hxy hA hu
