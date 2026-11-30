import CardinalityNineNoPenticsTripleCount

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Without five-sets, a six-set contains at most three different family
quartics, because their omitted pairs are disjoint. -/
theorem quartics_in_six_without_pentics_le_three
    (F : Finset (Finset V)) (S : Finset V) (s6 : S.card = 6)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noFive : ∀ A ∈ F, A.card ≠ 5) :
    (F.filter (fun A => A.card = 4 ∧ A ⊆ S)).card ≤ 3 := by
  classical
  let Q := F.filter (fun A => A.card = 4 ∧ A ⊆ S)
  have memQ (A : Finset V) (hA : A ∈ Q) : A ∈ F ∧ A.card = 4 ∧ A ⊆ S :=
    mem_filter.mp hA
  have dp (A : Finset V) (ha : A ∈ Q) (B : Finset V) (hb : B ∈ Q) (ne : A ≠ B) :
      Disjoint (S \ A) (S \ B) := by
    obtain ⟨ha,a4,sa⟩ := memQ A ha
    obtain ⟨hb,b4,sb⟩ := memQ B hb
    have t := union_subset sa sb
    have hi := card_le_card t
    rw [s6] at hi
    have lo : 4 < (A ∪ B).card := by
      by_contra! h
      have a : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
      have b : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact ne (a.trans b.symm)
    have nf := noFive _ (hu _ ha _ hb)
    have e : A ∪ B = S := eq_of_subset_of_card_le t (by omega)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have z : x ∈ A ∪ B := e.symm ▸ (mem_sdiff.mp hx).1
    exact (mem_union.mp z).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  have d : ((↑Q : Set (Finset V))).PairwiseDisjoint (fun A => S \ A) :=
    fun a ha b hb ne => dp a ha b hb ne
  have ss : Q.biUnion (fun A => S \ A) ⊆ S := by
    intro x hx
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hh).1
  have q := card_le_card ss
  rw [s6,card_biUnion d] at q
  have e : (∑ A ∈ Q, (S \ A).card) = Q.card*2 := by
    rw [show (∑ A ∈ Q, (S \ A).card) = ∑ _ ∈ Q, (2:ℕ) from sum_congr rfl
      (fun A ha => by rw [card_sdiff_of_subset (memQ _ ha).2.2,s6,(memQ _ ha).2.1])]
    simp
  rw [e] at q
  exact by change Q.card ≤ 3; omega

/-- With neither quintics nor seven-sets, every ordered pair of quartics
is either one of at most one disjoint companion per first quartic, or
is charged to a six-set that can receive at most six such pairs. -/
theorem nine_no_pentics_quartic_pair_budget
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nf : ∀ A ∈ F, A.card ≠ 5) (ns : ∀ A ∈ F, A.card ≠ 7) :
    let q := (F.filter (fun A => A.card = 4)).card
    let s := (F.filter (fun A => A.card = 6)).card
    q*q ≤ 6*s + 2*q := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  let S := F.filter (fun A => A.card = 6)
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
  have pSix (p : Finset V × Finset V) (hp : p ∈ P) : p.1 ∪ p.2 ∈ S := by
    obtain ⟨hpd,hi⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hpd
    obtain ⟨fa,a4⟩ := qmem _ ha
    obtain ⟨fb,b4⟩ := qmem _ hb
    have lo := big _ a4 _ b4 hne
    have wu := hu _ fa _ fb
    refine mem_filter.mpr ⟨wu,?_⟩
    have c := card_union_add_card_inter p.1 p.2
    have n : 0 < (p.1 ∩ p.2).card := by
      by_contra! e
      exact hi (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
    have p5 := nf _ wu
    have p7 := ns _ wu
    omega
  have per (R : Finset V) (hR : R ∈ S) : (P.filter (fun p => p.1 ∪ p.2 = R)).card ≤ 6 := by
    let X := F.filter (fun A => A.card = 4 ∧ A ⊆ R)
    have x3 : X.card ≤ 3 := quartics_in_six_without_pentics_le_three F R (mem_filter.mp hR).2 hu nf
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
  have sum := card_eq_sum_card_fiberwise (f := fun p : Finset V × Finset V => p.1 ∪ p.2)
    (s := P) (t := S) pSix
  have h : P.card ≤ 6*S.card := calc
    P.card = ∑ R ∈ S, (P.filter (fun p => p.1 ∪ p.2 = R)).card := sum
    _ ≤ ∑ _ ∈ S, (6:ℕ) := sum_le_sum per
    _ = 6*S.card := by simp [Nat.mul_comm]
  have p : P.card+D.card = Q.offDiag.card := by
    have c := card_filter_add_card_filter_not (s := Q.offDiag) (fun p => Disjoint p.1 p.2)
    change D.card + P.card = Q.offDiag.card at c
    omega
  have q : Q.offDiag.card + Q.card = Q.card*Q.card := by
    rw [offDiag_card,Nat.sub_add_cancel (Nat.le_mul_self _)]
  change Q.card*Q.card ≤ 6*S.card+2*Q.card
  omega

/-- Multiple octics, no five-sets and no seven-sets. Sextics are
unrestricted. This includes every possible count of sextics. -/
theorem cardinalityWeighted_nine_two_octics_no_five_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (nf : ∀ A ∈ F, A.card ≠ 5) (ns : ∀ A ∈ F, A.card ≠ 7)
    (hO : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let S := F.filter (fun A => A.card = 6)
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
  have cost : 15*T.card+9*Q.card ≤ 190+15*S.card := by
    have qpos : Q.card*Q.card ≤ 6*S.card+2*Q.card :=
      nine_no_pentics_quartic_pair_budget F U hU hsub hu nf ns
    by_cases q : Q.card ≤ 6
    · omega
    have l := Nat.mul_le_mul_left Q.card (by omega : 7 ≤ Q.card)
    omega
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  change 15*T.card+9*Q.card ≤ 80+_+15*S.card+33*_+55*_
  omega

#print axioms nine_no_pentics_quartic_pair_budget
#print axioms cardinalityWeighted_nine_two_octics_no_five_seven
end UnionClosedBoundary
