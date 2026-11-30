import CardinalityNineQuarticSeven

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Charge the pairs of quartics meeting in two points to sextics,
and those meeting in a single point to seven-sets. -/
theorem nine_no_pentics_quartic_pair_budget_with_sevens
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nf : ∀ A ∈ F, A.card ≠ 5) :
    let q := (F.filter (fun A => A.card = 4)).card
    let s := (F.filter (fun A => A.card = 6)).card
    let e := (F.filter (fun A => A.card = 7)).card
    q*q ≤ 6*s + 7*e + 2*q := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  let P := Q.offDiag.filter (fun p => ¬ Disjoint p.1 p.2)
  let D := Q.offDiag.filter (fun p => Disjoint p.1 p.2)
  have qmem (A : Finset V) (ha : A ∈ Q) : A ∈ F ∧ A.card = 4 := mem_filter.mp ha
  have big (A : Finset V) (a4 : A.card = 4) (B : Finset V) (b4 : B.card = 4) (h : A ≠ B) :
      4 < (A ∪ B).card := by
    by_contra! h'
    have e : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have g : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact h (e.trans g.symm)
  have dcap : D.card ≤ Q.card := by
    have inj : (D.image Prod.fst).card = D.card := by
      apply card_image_of_injOn
      intro p hp r hr eq
      obtain ⟨fp,dp⟩ := mem_filter.mp hp
      obtain ⟨fr,dr⟩ := mem_filter.mp hr
      obtain ⟨fA,fB,_⟩ := mem_offDiag.mp fp
      obtain ⟨rA,rB,_⟩ := mem_offDiag.mp fr
      apply Prod.ext eq
      by_contra ne
      have sb : p.2 ⊆ U \ p.1 := fun x hx =>
        mem_sdiff.mpr ⟨hsub _ (qmem _ fB).1 hx,fun h => Finset.disjoint_left.mp dp h hx⟩
      have sc : r.2 ⊆ U \ p.1 := fun x hx =>
        mem_sdiff.mpr ⟨hsub _ (qmem _ rB).1 hx,fun h => Finset.disjoint_left.mp dr (eq ▸ h) hx⟩
      have hi := card_le_card (union_subset sb sc)
      rw [card_sdiff_of_subset (hsub _ (qmem _ fA).1),hU,(qmem _ fA).2] at hi
      have lo := big _ (qmem _ fB).2 _ (qmem _ rB).2 ne
      have ho := nf _ (hu _ (qmem _ fB).1 _ (qmem _ rB).1)
      omega
    rw [← inj]
    apply card_le_card
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_offDiag.mp (mem_filter.mp hp).1).1
  have pSix (p : Finset V × Finset V) (hp : p ∈ P) : p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 6 ∨ (p.1 ∪ p.2).card = 7) := by
    obtain ⟨hpd,hi⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hpd
    obtain ⟨fa,a4⟩ := qmem _ ha
    obtain ⟨fb,b4⟩ := qmem _ hb
    have lo := big _ a4 _ b4 hne
    have wu := hu _ fa _ fb
    refine ⟨wu,?_⟩
    have c := card_union_add_card_inter p.1 p.2
    have n : 0 < (p.1 ∩ p.2).card := by
      by_contra! e
      exact hi (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
    have p5 := nf _ wu
    omega
  have perSix (R : Finset V) (r6 : R.card = 6) : (P.filter (fun p => p.1 ∪ p.2 = R)).card ≤ 6 := by
    let X := F.filter (fun A => A.card = 4 ∧ A ⊆ R)
    have x3 : X.card ≤ 3 := quartics_in_six_without_pentics_le_three F R r6 hu nf
    have ss : P.filter (fun p => p.1 ∪ p.2 = R) ⊆ X.offDiag := by
      intro p hp
      obtain ⟨hP,e⟩ := mem_filter.mp hp
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp (mem_filter.mp hP).1
      obtain ⟨hfa,a4⟩ := qmem _ ha
      obtain ⟨hfb,b4⟩ := qmem _ hb
      exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨hfa,a4,e ▸ subset_union_left⟩,
        mem_filter.mpr ⟨hfb,b4,e ▸ subset_union_right⟩,ne⟩
    have hi := card_le_card ss
    rw [offDiag_card] at hi
    rcases (show X.card = 0 ∨ X.card = 1 ∨ X.card = 2 ∨ X.card = 3 by omega) with w|w|w|w <;>
      rw [w] at hi <;> omega
  let num (R : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = R)).card
  have per (R : Finset V) (_ : R ∈ F) :
      num R ≤ (if R.card = 6 then 6 else 0) + (if R.card = 7 then 7 else 0) := by
    by_cases r6 : R.card = 6
    · simpa [r6] using perSix R r6
    by_cases r7 : R.card = 7
    · have e : P.filter (fun p => p.1 ∪ p.2 = R) ⊆
          Q.offDiag.filter (fun p => p.1 ∪ p.2 = R) := by
        intro p hp
        obtain ⟨h,e⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,e⟩
      have z := (card_le_card e).trans (quartic_seven_union_fibre_le_seven F R r7 hu nf)
      simpa [r7] using z
    have emp : P.filter (fun p => p.1 ∪ p.2 = R) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      have pp := (pSix p hp).2
      rw [e] at pp
      exact pp.elim r6 r7
    unfold num
    simp [emp]
  have sum : P.card = ∑ R ∈ F, num R := card_eq_sum_card_fiberwise
    (fun p hp => (pSix p hp).1)
  have h := sum_le_sum per
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h
  change (∑ R ∈ F, num R) ≤ S.card*6+E.card*7 at h
  rw [← sum] at h
  have p : P.card+D.card = Q.offDiag.card := by
    have c := card_filter_add_card_filter_not (s := Q.offDiag) (fun p => Disjoint p.1 p.2)
    change D.card + P.card = Q.offDiag.card at c
    omega
  have q : Q.offDiag.card + Q.card = Q.card*Q.card := by
    rw [offDiag_card,Nat.sub_add_cancel (Nat.le_mul_self _)]
  change Q.card*Q.card ≤ 6*S.card+7*E.card+2*Q.card
  omega

/-- At least two octics on nine points but no five-element member.
Both the sextic and seven-set counts are unrestricted. -/
theorem cardinalityWeighted_nine_two_octics_no_five
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (nf : ∀ A ∈ F, A.card ≠ 5)
    (hO : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  have tt : T.card ≤ 9 := by
    have bb := triple_count_le_used_points_without_single_intersection T (fun A ha => (mem_filter.mp ha).2)
      (fun A ha B hb e => by
        obtain ⟨hf,a3⟩ := mem_filter.mp ha
        obtain ⟨hg,b3⟩ := mem_filter.mp hb
        have w := card_union_add_card_inter A B
        exact nf _ (hu _ hf _ hg) (by omega))
    refine bb.trans ?_
    rw [← hU]
    apply card_le_card
    intro x hx
    obtain ⟨A,ha,hxA⟩ := mem_biUnion.mp hx
    exact hsub _ (mem_filter.mp ha).1 hxA
  have cost : 15*T.card+9*Q.card ≤ 190+15*S.card+33*E.card := by
    have qpos : Q.card*Q.card ≤ 6*S.card+7*E.card+2*Q.card :=
      nine_no_pentics_quartic_pair_budget_with_sevens F U hU hsub hu nf
    by_cases q : Q.card ≤ 6
    · omega
    have l := Nat.mul_le_mul_left Q.card (by omega : 7 ≤ Q.card)
    omega
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  change 15*T.card+9*Q.card ≤ 80+_+15*S.card+33*E.card+55*_
  omega

#print axioms nine_no_pentics_quartic_pair_budget_with_sevens
#print axioms cardinalityWeighted_nine_two_octics_no_five
end UnionClosedBoundary
