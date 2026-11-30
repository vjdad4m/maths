import CardinalityTriplesParity
import CardinalityQuarticsTriplesQuintics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem inter_card_lt_if_distinct (A C : Finset V) (eq : A.card=C.card) (ne : A≠C) :
    (A∩C).card < A.card := by
  by_contra! h
  have a := eq_of_subset_of_card_le (inter_subset_left : A∩C⊆A) h
  have c := eq_of_subset_of_card_le (inter_subset_right : A∩C⊆C) (eq ▸ h)
  exact ne (a.symm.trans c)

private theorem no_odd_intersection_outside_unique_five
    (F : Finset (Finset V)) (B A C : Finset V)
    (hu : ∀ A∈F, ∀ C∈F, A∪C∈F) (uniq : ∀ X∈F, X.card=5 → X=B)
    (aF : A∈F) (cF : C∈F) (a3 : A.card=3) (c3 : C.card=3)
    (ne : A≠C) (outer : ¬A⊆B ∨ ¬C⊆B) :
    (A∩C).card % 2 = 0 := by
  have k := inter_card_lt_if_distinct A C (a3.trans c3.symm) ne
  have u := card_union_add_card_inter A C
  by_contra! notEven
  have h : (A∪C).card=5 := by omega
  have b := uniq _ (hu _ aF _ cF) h
  exact outer.elim (fun h => h (b ▸ subset_union_left)) (fun h => h (b ▸ subset_union_right))

/-- One exceptional five-set can increase the bound of ten on the triples
by at most six. Complementary pairs incident to one point recover parity. -/
theorem triples_le_sixteen_of_unique_five
    (F : Finset (Finset V)) (U B : Finset V) (u10 : U.card=10) (b5 : B.card=5)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ C∈F, A∪C∈F)
    (uniq : ∀ X∈F, X.card=5 → X=B) :
    (F.filter (fun A => A.card=3)).card ≤ 16 := by
  classical
  let T := F.filter (fun A => A.card=3)
  let I := T.filter (fun A => A⊆B)
  let O := T.filter (fun A => ¬A⊆B)
  let M (z : V) := I.filter (fun A => z∉A)
  have interIO : Disjoint O I := by
    apply disjoint_left.mpr
    intro A hO hI
    exact (mem_filter.mp hO).2 (mem_filter.mp hI).2
  have eT : O∪I=T := by
    ext A
    simp [O,I,←and_or_left,or_comm]
    exact fun _ => em _
  have nT : T.card = O.card+I.card := by
    rw [←eT,card_union_of_disjoint interIO]
  have i10 : I.card≤10 := by
    have h : I ⊆ B.powersetCard 3 := by
      intro A hA
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hA).2,(mem_filter.mp (mem_filter.mp hA).1).2⟩
    exact (card_le_card h).trans (by rw [card_powersetCard,b5]; decide)
  obtain ⟨z,zB,large⟩ := exists_max_image B (fun z => (M z).card)
    (card_pos.mp (by omega : 0<B.card))
  have cc : (∑ x∈B, (M x).card) = 2*I.card := by
    have d : (∑ x∈B, (M x).card) = ∑ A∈I, (B\A).card := by
      simp only [card_eq_sum_ones,M,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [← sum_filter]
      congr 1
      ext x
      simp
    rw [d]
    have e : (∑ A∈I, (B\A).card) = ∑ _∈I, (2:ℕ) := by
      apply sum_congr rfl
      intro A hA
      have h := mem_filter.mp hA
      rw [card_sdiff_of_subset h.2,b5,(mem_filter.mp h.1).2]
    rw [e]
    simp [Nat.mul_comm]
  have six : I.card ≤ (M z).card+6 := by
    have m : (∑ x∈B, (M x).card) ≤ ∑ _∈B, (M z).card :=
      sum_le_sum (fun x hx => large x hx)
    rw [cc] at m
    simp [b5] at m
    omega
  let J := O∪M z
  have jt : J⊆T := by
    intro A hA
    rcases mem_union.mp hA with o|i
    · exact (mem_filter.mp o).1
    · exact (mem_filter.mp (mem_filter.mp i).1).1
  have ev : ∀ A∈J, ∀ C∈J, A≠C → (A∩C).card%2=0 := by
    intro A hA C hC ne
    obtain ⟨aF,a3⟩ := mem_filter.mp (jt hA)
    obtain ⟨cF,c3⟩ := mem_filter.mp (jt hC)
    rcases mem_union.mp hA with oA|iA
    · exact no_odd_intersection_outside_unique_five F B A C hu uniq aF cF a3 c3 ne
        (Or.inl (mem_filter.mp oA).2)
    rcases mem_union.mp hC with oC|iC
    · exact no_odd_intersection_outside_unique_five F B A C hu uniq aF cF a3 c3 ne
        (Or.inr (mem_filter.mp oC).2)
    have bA := (mem_filter.mp (mem_filter.mp iA).1).2
    have bC := (mem_filter.mp (mem_filter.mp iC).1).2
    have e : A∪C ⊆ B.erase z := by
      intro x hx
      rcases mem_union.mp hx with p|p
      · exact mem_erase.mpr ⟨fun h => (mem_filter.mp iA).2 (h ▸ p),bA p⟩
      · exact mem_erase.mpr ⟨fun h => (mem_filter.mp iC).2 (h ▸ p),bC p⟩
    have g := card_le_card e
    rw [card_erase_of_mem zB,b5] at g
    have k := inter_card_lt_if_distinct A C (a3.trans c3.symm) ne
    have total := card_union_add_card_inter A C
    omega
  have j10 := card_of_odd_even_intersections_le U J
    (fun A hA => hsub A (mem_filter.mp (jt hA)).1)
    (fun A hA => by rw [(mem_filter.mp (jt hA)).2]) ev
  have disj : Disjoint O (M z) := interIO.mono_right (filter_subset _ _)
  change (O∪M z).card≤U.card at j10
  rw [card_union_of_disjoint disj,u10] at j10
  change T.card ≤16
  omega

/-- Charge each repeated contained triple to its five-element union,
using the earlier quartic-incidence bound. -/
theorem fours_le_thirtytwo_of_unique_five
    (F : Finset (Finset V)) (U B : Finset V) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ C∈F, A∪C∈F)
    (uniq : ∀ X∈F, X.card=5 → X=B) :
    (F.filter (fun A => A.card=4)).card ≤ 32 := by
  classical
  let A := F.filter (fun X => X.card=4)
  let C := F.filter (fun X => X.card=5)
  have ht : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro X xF Y yF
    exact (uniq _ (mem_filter.mp xF).1 (mem_filter.mp xF).2).trans
      (uniq _ (mem_filter.mp yF).1 (mem_filter.mp yF).2).symm
  have h := four_quartics_le_triples_plus_ten_quintics A C U
    (fun X hx => ⟨hsub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    (fun X hx => ⟨hsub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    (fun X hx Y hy _ hi => by
      obtain ⟨hx,hX4⟩ := mem_filter.mp hx
      obtain ⟨hy,hY4⟩ := mem_filter.mp hy
      have hh := card_union_add_card_inter X Y
      exact mem_filter.mpr ⟨hu X hx Y hy,by omega⟩)
  rw [u10, show Nat.choose 10 3=120 by decide] at h
  change A.card≤32
  omega

#print axioms triples_le_sixteen_of_unique_five
#print axioms fours_le_thirtytwo_of_unique_five
end UnionClosedBoundary
