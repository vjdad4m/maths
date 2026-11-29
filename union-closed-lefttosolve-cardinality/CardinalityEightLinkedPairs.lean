import CardinalityEightUniqueSix

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem score_on_carrier (W A : Finset V) :
    (∑ k ∈ W, contribution k A) =
      ((W ∩ A).card : ℤ) * A.card -
        ((W.card : ℤ) - (W ∩ A).card) * ((A.card : ℤ) + 1) := by
  classical
  rw [← sum_filter_add_sum_filter_not W (fun k => k ∈ A)]
  have hp : ∀ k ∈ W.filter (fun k => k ∈ A), contribution k A = (A.card : ℤ) := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hn : ∀ k ∈ W.filter (fun k => k ∉ A), contribution k A = -(A.card : ℤ) - 1 := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hpos : W.filter (fun k => k ∈ A) = W ∩ A := by ext k; simp
  have hneg : W.filter (fun k => k ∉ A) = W \ A := by ext k; simp
  have hj := card_sdiff_add_card_inter W A
  rw [sum_congr rfl hp,sum_congr rfl hn,hpos,hneg,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hci : ((W \ A).card : ℤ) = W.card - (W ∩ A).card := by omega
  rw [hci]
  ring


/-- If size seven is absent, the two missing elements of any six-set
occur together in every member of an eight-element family. -/
theorem six_missing_pair (F : Finset (Finset V)) (U C : Finset V)
    (hU : U.card = 8) (hC : C.card = 6) (hcF : C ∈ F)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : ∀ A ∈ F, A.card ≠ 7)
    (A : Finset V) (hA : A ∈ F) : A ⊆ C ∨ U \ C ⊆ A := by
  classical
  by_cases hra : A ⊆ C
  · exact Or.inl hra
  right
  have hf := hu C hcF A hA
  have hsub' := hsub _ hf
  have hle := card_le_card hsub'
  have hgt : 6 < (C ∪ A).card := by
    by_contra h
    have ee : C = C ∪ A := eq_of_subset_of_card_le subset_union_left (by omega)
    exact hra (ee.symm ▸ subset_union_right)
  have hn := h7 _ hf
  have eq : C ∪ A = U := eq_of_subset_of_card_le hsub' (by omega)
  intro x hx
  obtain ⟨hxU,hxC⟩ := mem_sdiff.mp hx
  rw [← eq] at hxU
  exact (mem_union.mp hxU).resolve_left hxC

theorem six_pair_union (F : Finset (Finset V)) (U C D : Finset V)
    (hU : U.card = 8) (c6 : C.card = 6) (d6 : D.card = 6)
    (hc : C ∈ F) (hd : D ∈ F) (hne : C ≠ D)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : ∀ A ∈ F, A.card ≠ 7) :
    C ∪ D = U := by
  have hF := hu C hc D hd
  have hle := card_le_card (hsub _ hF)
  have hgt := card_union_gt_of_same_card C D (c6.trans d6.symm) hne
  have hn := h7 _ hF
  exact eq_of_subset_of_card_le (hsub _ hF) (by omega)

private theorem average_on_six_container (F : Finset (Finset V)) (U C D : Finset V)
    (hU : U.card = 8) (c6 : C.card = 6) (d6 : D.card = 6)
    (hc : C ∈ F) (hd : D ∈ F) (htop : U ∈ F) (hne : C ≠ D)
    (hcD : (D ∩ C).card = 4)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hcover : ∀ A ∈ F, A = U ∨ A = C ∨ A ⊆ D) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Z := F.filter (fun A => A.card = 0)
  have ht : T.card ≤ 20 := by
    calc
      T.card ≤ (D.powersetCard 3).card := card_le_card (fun A ha => by
        obtain ⟨hA,h3⟩ := mem_filter.mp ha
        have hx := hcover A hA
        have h1 : A ≠ U := fun h => by rw [h,hU] at h3; omega
        have h2 : A ≠ C := fun h => by rw [h,c6] at h3; omega
        exact mem_powersetCard.mpr ⟨(hx.resolve_left h1).resolve_left h2,h3⟩)
      _ = 20 := by rw [card_powersetCard,d6]; decide
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A hA B hB =>
    (card_eq_zero.mp (mem_filter.mp hA).2).trans (card_eq_zero.mp (mem_filter.mp hB).2).symm)
  let lo (A : Finset V) : ℤ :=
    (if A = U then 48 else 0) + (if A = D then 36 else 0) +
    (if A.card = 0 then -6 else 0) + (if A.card = 3 then -3 else 0)
  have each (A : Finset V) (ha : A ∈ F) : lo A ≤ ∑ k ∈ D, contribution k A := by
    by_cases hu' : A = U
    · subst A
      have hUD : U ≠ D := by intro e; rw [e,d6] at hU; omega
      rw [score_on_carrier,inter_eq_left.mpr (hsub D hd)]
      norm_num [lo,hUD,hU,d6,-Finset.card_eq_zero]
    by_cases hd' : A = D
    · subst A
      rw [sum_contribution D D Subset.rfl]
      norm_num [lo,hu',d6,-Finset.card_eq_zero]
    rcases (hcover A ha).resolve_left hu' with rfl|hh
    · rw [score_on_carrier,hcD,d6,c6]
      norm_num [lo,hu',hne,c6,-Finset.card_eq_zero]
    · have hl : A.card ≤ 6 := d6 ▸ card_le_card hh
      have rank : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by
        by_cases hn : A.Nonempty
        · have := hshort A ha hn
          omega
        · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
      rw [sum_contribution D A hh,d6]
      rcases rank with j|j|j|j|j <;>
        norm_num [lo,hu',hd',j,-Finset.card_eq_zero]
  have sing (X : Finset V) (hx : X ∈ F) : F.filter (fun A => A = X) = {X} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hx
  have hs : 0 ≤ ∑ A ∈ F, lo A := by
    simp only [lo,sum_add_distrib,← sum_filter,sing U htop,sing D hd,sum_const,nsmul_eq_mul]
    change 0 ≤ (1 : ℤ)*48 + (1 : ℤ)*36 + (Z.card : ℤ)*(-6) + (T.card : ℤ)*(-3)
    omega
  have total : 0 ≤ ∑ k ∈ D, score F k := by
    simp only [score,sum_comm (s := D) (t := F)]
    exact hs.trans (sum_le_sum each)
  by_contra h
  exact (not_lt_of_ge total) (sum_neg (fun k _ => lt_of_not_ge (fun hk =>
    h ⟨k,(score_nonneg_iff F k).1 hk⟩)) (card_pos.mp (by omega)))

/-- Exactly two six-sets and two triples outside one of them force every
other member to lie inside the other six-set. -/
theorem cardinalityWeighted_eight_two_sixes_linked_triples
    (F : Finset (Finset V)) (U C D A B : Finset V)
    (hU : U.card = 8) (c6 : C.card = 6) (d6 : D.card = 6)
    (hc : C ∈ F) (hd : D ∈ F) (htop : U ∈ F) (hne : C ≠ D)
    (hsub : ∀ X ∈ F, X ⊆ U)
    (hu : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hshort : ∀ X ∈ F, X.Nonempty → 3 ≤ X.card)
    (h7 : ∀ X ∈ F, X.card ≠ 7)
    (h6 : ∀ X ∈ F, X.card = 6 → X = C ∨ X = D)
    (haF : A ∈ F) (hbF : B ∈ F) (ha3 : A.card = 3) (hb3 : B.card = 3)
    (haC : ¬ A ⊆ C) (hbC : ¬ B ⊆ C) (hAB : A ≠ B) :
    ∃ k : V, (∑ X ∈ F.filter (fun X => k ∉ X), (X.card + 1)) ≤
      ∑ X ∈ F.filter (fun X => k ∈ X), X.card := by
  classical
  let P := U \ C
  let Q := U \ D
  have p2 : P.card = 2 := by rw [card_sdiff_of_subset (hsub C hc),hU,c6]
  have q2 : Q.card = 2 := by rw [card_sdiff_of_subset (hsub D hd),hU,d6]
  have hCD := six_pair_union F U C D hU c6 d6 hc hd hne hsub hu h7
  have hdC : (D ∩ C).card = 4 := by
    have eq := card_union_add_card_inter C D
    rw [hCD,hU,c6,d6,inter_comm] at eq
    omega
  have pd : P ⊆ D := by
    intro x hx
    obtain ⟨hu',hc'⟩ := mem_sdiff.mp hx
    rw [← hCD] at hu'
    exact (mem_union.mp hu').resolve_left hc'
  have pq : Disjoint P Q := disjoint_left.mpr (fun x hx hq => (mem_sdiff.mp hq).2 (pd hx))
  have hpq4 : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint pq,p2,q2]
  have pA := (six_missing_pair F U C hU c6 hc hsub hu h7 A haF).resolve_left haC
  have pB := (six_missing_pair F U C hU c6 hc hsub hu h7 B hbF).resolve_left hbC
  have ad : A ⊆ D := (six_missing_pair F U D hU d6 hd hsub hu h7 A haF).resolve_right
    (fun h => by have j : (P ∪ Q).card ≤ A.card := card_le_card (union_subset pA h); omega)
  have bd : B ⊆ D := (six_missing_pair F U D hU d6 hd hsub hu h7 B hbF).resolve_right
    (fun h => by have j : (P ∪ Q).card ≤ B.card := card_le_card (union_subset pB h); omega)
  have pNot (X : Finset V) (h : P ⊆ X) : ¬ X ⊆ C := by
    intro hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    exact (mem_sdiff.mp hx).2 (hh (h hx))
  have qNot (X : Finset V) (h : Q ⊆ X) : ¬ X ⊆ D := by
    intro hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact (mem_sdiff.mp hx).2 (hh (h hx))
  have bothRank6 (X : Finset V) (hX : X ∈ F) (px : P ⊆ X) (qx : Q ⊆ X) :
      X.card ≠ 6 := by
    intro h
    rcases h6 X hX h with e|e
    · exact pNot X px (e ▸ Subset.rfl)
    · exact qNot X qx (e ▸ Subset.rfl)
  have dQ (X : Finset V) (hx : X ⊆ D) : Disjoint X Q :=
    disjoint_left.mpr (fun x xx xq => (mem_sdiff.mp xq).2 (hx xx))
  have noBoth5 (X : Finset V) (hx : X ∈ F) (hx5 : X.card = 5)
      (px : P ⊆ X) (qx : Q ⊆ X) : False := by
    have force (Y : Finset V) (hy : Y ∈ F) (hy3 : Y.card = 3) (py : P ⊆ Y) : Y ⊆ X := by
      have hin := card_le_card (subset_inter py px)
      rw [p2] at hin
      have hj := card_union_add_card_inter Y X
      have no := bothRank6 (Y ∪ X) (hu Y hy X hx)
        (px.trans subset_union_right) (qx.trans subset_union_right)
      have e : X = Y ∪ X := eq_of_subset_of_card_le subset_union_right (by omega)
      exact e.symm ▸ subset_union_left
    have hAB4 : 4 ≤ (A ∪ B).card := by
      have hh := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hAB
      omega
    have hdl := dQ (A ∪ B) (union_subset ad bd)
    have hw := card_le_card (show (A ∪ B) ∪ Q ⊆ X from
      union_subset (union_subset (force A haF ha3 pA) (force B hbF hb3 pB)) qx)
    rw [card_union_of_disjoint hdl,q2,hx5] at hw
    omega
  have bothOnlyTop (X : Finset V) (hx : X ∈ F) (px : P ⊆ X) (qx : Q ⊆ X) : X = U := by
    have hj := card_le_card (union_subset px qx)
    rw [hpq4] at hj
    have hh := card_le_card (hsub X hx)
    have hN6 := bothRank6 X hx px qx
    have hN7 := h7 X hx
    rcases (show X.card = 4 ∨ X.card = 5 ∨ X.card = 8 by omega) with j|j|j
    · exfalso
      have hl := card_le_card (show A ∪ Q ⊆ A ∪ X from
        union_subset subset_union_left (qx.trans subset_union_right))
      rw [card_union_of_disjoint (dQ A ad),ha3,q2] at hl
      have hin := card_le_card (subset_inter pA px)
      rw [p2] at hin
      have hcard := card_union_add_card_inter A X
      exact noBoth5 (A ∪ X) (hu A haF X hx) (by omega)
        (px.trans subset_union_right) (qx.trans subset_union_right)
    · exact (noBoth5 X hx j px qx).elim
    · exact eq_of_subset_of_card_le (hsub X hx) (by omega)
  apply average_on_six_container F U C D hU c6 d6 hc hd htop hne hdC hsub hshort
  intro X hx
  by_cases hXU : X = U
  · exact Or.inl hXU
  by_cases hXC : X = C
  · exact Or.inr (Or.inl hXC)
  apply Or.inr ∘ Or.inr
  by_contra hXD
  have qX := (six_missing_pair F U D hU d6 hd hsub hu h7 X hx).resolve_left hXD
  have hX5 : X.card ≤ 5 := by
    have hu' := card_le_card (hsub X hx)
    have hj := h7 X hx
    have hX6 : X.card ≠ 6 := fun h => hXD (((h6 X hx h).resolve_left hXC) ▸ Subset.rfl)
    have hX8 : X.card ≠ 8 := fun h => hXU (eq_of_subset_of_card_le (hsub X hx) (by omega))
    omega
  have eq (Y : Finset V) (hy : Y ∈ F) (hy3 : Y.card = 3) (py : P ⊆ Y) :
      Y = U \ X := by
    have htop' := bothOnlyTop (Y ∪ X) (hu Y hy X hx)
      (py.trans subset_union_left) (qX.trans subset_union_right)
    have hi := card_union_add_card_inter Y X
    rw [htop',hU,hy3] at hi
    have hnil : Y ∩ X = ∅ := card_eq_zero.mp (by omega)
    refine eq_of_subset_of_card_le ?_ (by rw [card_sdiff_of_subset (hsub X hx),hU,hy3]; omega)
    intro x hxY
    refine mem_sdiff.mpr ⟨hsub Y hy hxY,fun hxX => ?_⟩
    have hp : x ∈ Y ∩ X := mem_inter.mpr ⟨hxY,hxX⟩
    simp [hnil] at hp
  exact hAB ((eq A haF ha3 pA).trans (eq B hbF hb3 pB).symm)

#print axioms six_missing_pair
#print axioms cardinalityWeighted_eight_two_sixes_linked_triples
end UnionClosedBoundary
