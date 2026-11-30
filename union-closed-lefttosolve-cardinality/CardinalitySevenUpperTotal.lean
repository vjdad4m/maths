import CardinalitySevenUpperMissingCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Sum of the shifted point scores of a rank-`r` set across six
optional points when five other points are always present. -/
def sevenUpperRankWeight (r : ℕ) : ℤ :=
  (2*(r:ℤ)+11)*r - 6*(r+6)

omit [DecidableEq V] in
private theorem sevenUpperRank_expansion (T : Finset (Finset V))
    (cap : ∀ A∈T, A.card≤6) :
    let C := fun k : ℕ => (T.filter (fun A => A.card=k)).card
    (∑ A∈T, sevenUpperRankWeight A.card) =
      -36*(C 0:ℤ)-29*C 1-18*C 2-3*C 3+16*C 4+39*C 5+66*C 6 := by
  classical
  let C (k : ℕ) := (T.filter (fun A => A.card=k)).card
  have e (A : Finset V) (ha : A∈T) : sevenUpperRankWeight A.card =
      (if A.card=0 then (-36:ℤ) else 0) +
      (if A.card=1 then (-29:ℤ) else 0) +
      (if A.card=2 then (-18:ℤ) else 0) +
      (if A.card=3 then (-3:ℤ) else 0) +
      (if A.card=4 then (16:ℤ) else 0) +
      (if A.card=5 then (39:ℤ) else 0) +
      (if A.card=6 then (66:ℤ) else 0) := by
    have h := cap A ha
    rcases (show A.card=0 ∨ A.card=1 ∨ A.card=2 ∨ A.card=3 ∨
      A.card=4 ∨ A.card=5 ∨ A.card=6 by omega) with c|c|c|c|c|c|c <;> rw [c] <;> decide
  rw [sum_congr rfl e]
  simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  change (C 0:ℤ)*(-36)+C 1*(-29)+C 2*(-18)+C 3*(-3)+C 4*16+C 5*39+C 6*66 =
    -36*(C 0:ℤ)-29*C 1-18*C 2-3*C 3+16*C 4+39*C 5+66*C 6
  omega

/-- The six optional scores in a seven-coatom large upper block have
total at least -11. A negative total requires a unique missing
singleton, ten missing quadruples, and a present empty footprint. -/
theorem sevenUpper_total_lower
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card=6)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (high : ∀ A⊆U, 5≤A.card → A∈F) :
    let W := ∑ A∈F, sevenUpperRankWeight A.card
    (-11:ℤ)≤W ∧ (W<0 →
      (missingUpperRank F U 1).card=1 ∧
      (missingUpperRank F U 4).card=10 ∧
      (missingUpperRank F U 0).card=0) := by
  classical
  let P := U.powerset
  let D := P \ F
  let M := missingUpperRank F U
  have rankP (r : ℕ) : (P.filter (fun A => A.card=r)).card=Nat.choose 6 r := by
    have e : P.filter (fun A => A.card=r)=U.powersetCard r := by
      ext A
      exact ⟨fun m => mem_powersetCard.mpr
        ⟨mem_powerset.mp (mem_filter.mp m).1,(mem_filter.mp m).2⟩,
        fun m => mem_filter.mpr
        ⟨mem_powerset.mpr (mem_powersetCard.mp m).1,(mem_powersetCard.mp m).2⟩⟩
    rw [e,card_powersetCard,hU]
  have full : (∑ A∈P, sevenUpperRankWeight A.card)=0 := by
    have s := sevenUpperRank_expansion P (fun A a => (card_le_card (mem_powerset.mp a)).trans_eq hU)
    simp only at s
    simp only [rankP] at s
    exact s.trans (by decide)
  have filt (r : ℕ) : D.filter (fun A => A.card=r)=M r := by
    ext A
    constructor
    · intro m
      obtain ⟨aD,ar⟩ := mem_filter.mp m
      obtain ⟨aP,an⟩ := mem_sdiff.mp aD
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨mem_powerset.mp aP,ar⟩,an⟩
    · intro m
      obtain ⟨h,an⟩ := mem_sdiff.mp m
      obtain ⟨aU,ar⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powerset.mpr aU,an⟩,ar⟩
  have stop (r : ℕ) (h : 5≤r) : (M r).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A am
    obtain ⟨m,n⟩ := mem_sdiff.mp am
    obtain ⟨sb,eq⟩ := mem_powersetCard.mp m
    exact n (high A sb (eq.symm ▸ h))
  have mass : (∑ A∈D, sevenUpperRankWeight A.card) =
      16*((M 4).card:ℤ)-36*(M 0).card-29*(M 1).card-18*(M 2).card-3*(M 3).card := by
    have s := sevenUpperRank_expansion D (fun A a =>
      (card_le_card (mem_powerset.mp (mem_sdiff.mp a).1)).trans_eq hU)
    simp only at s
    simp only [filt,stop 5 (by decide),stop 6 (by decide)] at s
    omega
  have fd : Disjoint F D := disjoint_left.mpr (fun A af ad => (mem_sdiff.mp ad).2 af)
  have cover : F∪D=P := by
    ext A
    constructor
    · intro a
      rcases mem_union.mp a with af|ad
      · exact mem_powerset.mpr (hsub A af)
      · exact (mem_sdiff.mp ad).1
    · intro p
      by_cases aF : A∈F
      · exact mem_union_left _ aF
      · exact mem_union_right _ (mem_sdiff.mpr ⟨p,aF⟩)
  have total := sum_union (f := fun A => sevenUpperRankWeight A.card) fd
  rw [cover,full,mass] at total
  let L : ℤ := 16*((M 4).card:ℤ)-36*(M 0).card-29*(M 1).card-18*(M 2).card-3*(M 3).card
  have b := six_optional_missing_budget F U hU hu
  change L≤11 ∧ (0<L → (M 1).card=1 ∧ (M 4).card=10 ∧ (M 0).card=0) at b
  obtain ⟨bound,classify⟩ := b
  change 0=(∑ A∈F,sevenUpperRankWeight A.card)+L at total
  change (-11:ℤ)≤(∑ A∈F,sevenUpperRankWeight A.card) ∧
    ((∑ A∈F,sevenUpperRankWeight A.card)<0 →
      (M 1).card=1 ∧ (M 4).card=10 ∧ (M 0).card=0)
  constructor
  · omega
  · intro bad
    apply classify
    omega

#print axioms sevenUpper_total_lower

/-- All footprints avoiding point zero, together with the coatoms and top. -/
def sevenUpperSharp : Finset (Finset (Fin 6)) :=
  ((univ : Finset (Fin 6)).erase 0).powerset ∪
    ((univ : Finset (Fin 6)).powerset.filter (fun A => 5≤A.card))

theorem sevenUpper_total_sharp :
    (∀ A∈sevenUpperSharp, ∀ B∈sevenUpperSharp, A∪B∈sevenUpperSharp) ∧
    (∀ A : Finset (Fin 6), 5≤A.card → A∈sevenUpperSharp) ∧
    (∑ A∈sevenUpperSharp, sevenUpperRankWeight A.card) = -11 := by
  refine ⟨?_,?_,by decide +kernel⟩
  · intro A aF B bF
    rcases mem_union.mp aF with asmall|ahigh
    · rcases mem_union.mp bF with bsmall|bhigh
      · exact mem_union_left _ (mem_powerset.mpr
          (union_subset (mem_powerset.mp asmall) (mem_powerset.mp bsmall)))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
          (mem_filter.mp bhigh).2.trans (card_le_card subset_union_right)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        (mem_filter.mp ahigh).2.trans (card_le_card subset_union_left)⟩)
  · intro A a5
    exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),a5⟩)

#print axioms sevenUpper_total_sharp

/-- The negative upper-total case is one explicit family, up to
renaming its distinguished optional point. -/
theorem sevenUpper_negative_exact
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card=6)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (high : ∀ A⊆U, 5≤A.card → A∈F)
    (neg : (∑ A∈F, sevenUpperRankWeight A.card)<0) :
    ∃ i∈U, F=(U.erase i).powerset ∪ (U.powerset.filter (fun A => 5≤A.card)) := by
  classical
  let M := missingUpperRank F U
  obtain ⟨h1,h4,h0⟩ := (sevenUpper_total_lower F U hU hsub hu high).2 neg
  change (M 1).card=1 at h1
  change (M 4).card=10 at h4
  change (M 0).card=0 at h0
  obtain ⟨I,one⟩ := card_eq_one.mp h1
  have iM : I∈M 1 := one.symm ▸ mem_singleton_self _
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp (mem_sdiff.mp iM).1).2
  have iU : i∈U := singleton_subset_iff.mp (mem_powersetCard.mp (mem_sdiff.mp iM).1).1
  have expose (A : Finset V) (aU : A⊆U) (aN : A.Nonempty) (aF : A∉F) :
      i∈A ∧ ∀ B⊆A, i∈B → B∉F := by
    obtain ⟨j,ja,uncovered⟩ := (missing_union_has_uncovered_point F A aN hu).mp aF
    have single : ({j}:Finset V)∉F := fun h =>
      uncovered _ h (singleton_subset_iff.mpr ja) (mem_singleton_self _)
    have jM : ({j}:Finset V)∈M 1 := mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (aU ja),card_singleton _⟩,single⟩
    have eq : j=i := singleton_injective (mem_singleton.mp (one ▸ jM))
    subst j
    exact ⟨ja,fun B bA ib bF => uncovered B bF bA ib⟩
  have every : M 4⊆rankSupersets U {i} 4 := by
    intro A aM
    obtain ⟨aP,aN⟩ := mem_sdiff.mp aM
    obtain ⟨aU,e⟩ := mem_powersetCard.mp aP
    exact mem_filter.mpr ⟨aP,singleton_subset_iff.mpr (expose A aU (card_pos.mp (by omega)) aN).1⟩
  have exactFour : M 4=rankSupersets U {i} 4 := by
    apply eq_of_subset_of_card_le every
    rw [card_rankSupersets _ _ _ (singleton_subset_iff.mpr iU) (by simp),hU,card_singleton,h4]
    decide
  have allLow (A : Finset V) (aU : A⊆U) (a4 : A.card≤4) (ia : i∈A) : A∉F := by
    have poss : (rankSupersets U A 4).Nonempty := by
      apply card_pos.mp
      rw [card_rankSupersets U A 4 aU a4,hU]
      exact Nat.choose_pos (by omega)
    obtain ⟨B,b⟩ := poss
    obtain ⟨bP,aB⟩ := mem_filter.mp b
    have bM : B∈M 4 := exactFour.symm ▸ mem_filter.mpr
      ⟨bP,singleton_subset_iff.mpr (aB ia)⟩
    obtain ⟨bU,b4⟩ := mem_powersetCard.mp bP
    exact (expose B bU (card_pos.mp (by omega)) (mem_sdiff.mp bM).2).2 A aB ia
  refine ⟨i,iU,?_⟩
  ext A
  constructor
  · intro aF
    have aU := hsub A aF
    by_cases big : 5≤A.card
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr aU,big⟩)
    · have ia : i∉A := fun q => allLow A aU (by omega) q aF
      refine mem_union_left _ (mem_powerset.mpr (fun x hx => mem_erase.mpr ⟨?_,aU hx⟩))
      exact fun e => ia (e ▸ hx)
  · intro hA
    rcases mem_union.mp hA with small|big
    · have sub := mem_powerset.mp small
      have sU := sub.trans (erase_subset _ _)
      have ni : i∉A := fun ia => (notMem_erase i U) (sub ia)
      by_contra! aF
      by_cases ne : A.Nonempty
      · exact ni (expose A sU ne aF).1
      have e : A=∅ := not_nonempty_iff_eq_empty.mp ne
      have hz : A∈M 0 := mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨sU,card_eq_zero.mpr e⟩,aF⟩
      have q := card_pos.mpr ⟨A,hz⟩
      omega
    · obtain ⟨d,e⟩ := mem_filter.mp big
      exact high _ (mem_powerset.mp d) e

#print axioms sevenUpper_negative_exact
end UnionClosedBoundary
