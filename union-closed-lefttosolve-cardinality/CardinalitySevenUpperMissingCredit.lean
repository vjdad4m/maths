import CardinalityMissingUnionWitness
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def rankSupersets (U B : Finset V) (r : ℕ) : Finset (Finset V) :=
  (U.powersetCard r).filter (fun A => B⊆A)

theorem card_rankSupersets (U B : Finset V) (r : ℕ)
    (hBU : B⊆U) (hr : B.card≤r) :
    (rankSupersets U B r).card=(U.card-B.card).choose (r-B.card) := by
  classical
  let P := (U\B).powersetCard (r-B.card)
  let f := fun C : Finset V => C∪B
  have im : P.image f=rankSupersets U B r := by
    ext A
    constructor
    · intro hx
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hx
      obtain ⟨cSub,cN⟩ := mem_powersetCard.mp hC
      have dis : Disjoint C B :=
        disjoint_left.mpr (fun x c b => (mem_sdiff.mp (cSub c)).2 b)
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr
        ⟨union_subset (cSub.trans sdiff_subset) hBU,?_⟩,subset_union_right⟩
      change (C∪B).card=r
      rw [card_union_of_disjoint dis,cN]
      omega
    · intro hx
      obtain ⟨hel,bSub⟩ := mem_filter.mp hx
      obtain ⟨aSub,aN⟩ := mem_powersetCard.mp hel
      exact mem_image.mpr ⟨A\B,mem_powersetCard.mpr ⟨sdiff_subset_sdiff aSub Subset.rfl,by
        rw [card_sdiff_of_subset bSub,aN]⟩,sdiff_union_of_subset bSub⟩
  have inj : Set.InjOn f P := by
    intro C cP D dP e
    have recover (A : Finset V) (aP : A∈P) : (A∪B)\B=A := by
      have sb := (mem_powersetCard.mp aP).1
      ext x
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h|h,n⟩
        · exact h
        · exact (n h).elim
      · intro h
        exact ⟨Or.inl h,(mem_sdiff.mp (sb h)).2⟩
    exact (recover C cP).symm.trans
      ((congrArg (fun A : Finset V => A\B) e).trans (recover D dP))
  rw [←im,card_image_of_injOn inj,show P.card=(U\B).card.choose (r-B.card) from card_powersetCard _ _,
    card_sdiff_of_subset hBU]

def missingUpperRank (F : Finset (Finset V)) (U : Finset V) (r : ℕ) : Finset (Finset V) :=
  U.powersetCard r \ F

private theorem two_way_card (P Q : Finset (Finset V)) :
    (∑ A∈P, (Q.filter (fun B => B⊆A)).card) =
      ∑ B∈Q, (P.filter (fun A => B⊆A)).card := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Witnessed missing quadruples force missing pairs and triples.
In a six-point quotient the only possible positive missing-rank
budget has one missing singleton and all ten quadruples through it. -/
theorem six_optional_missing_budget
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card=6)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    let M := missingUpperRank F U
    let loss : ℤ := 16*((M 4).card:ℤ)-36*(M 0).card-29*(M 1).card-
      18*(M 2).card-3*(M 3).card
    loss≤11 ∧ (0<loss → (M 1).card=1 ∧ (M 4).card=10 ∧ (M 0).card=0) := by
  classical
  let M := missingUpperRank F U
  let loss : ℤ := 16*((M 4).card:ℤ)-36*(M 0).card-29*(M 1).card-
    18*(M 2).card-3*(M 3).card
  change loss≤11 ∧ (0<loss → (M 1).card=1 ∧ (M 4).card=10 ∧ (M 0).card=0)
  have hmass : loss = 16*((M 4).card:ℤ)-36*(M 0).card-29*(M 1).card-
    18*(M 2).card-3*(M 3).card := rfl
  have hcap : (M 4).card≤15 := by
    have h := card_le_card (sdiff_subset : M 4⊆U.powersetCard 4)
    rwa [card_powersetCard,hU] at h
  have witness (A : Finset V) (aM : A∈M 4) :
      ∃ x∈A, ({x}:Finset V)∈M 1 ∧ ∀ B⊆A, x∈B → B∉F := by
    obtain ⟨hm,af⟩ := mem_sdiff.mp aM
    obtain ⟨aU,a4⟩ := mem_powersetCard.mp hm
    have ne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,ia,missing⟩ := (missing_union_has_uncovered_point F A ne hu).mp af
    have singU : ({i}:Finset V)⊆U := singleton_subset_iff.mpr (aU ia)
    have notIn : ({i}:Finset V)∉F := fun h =>
      missing _ h (singleton_subset_iff.mpr ia) (mem_singleton_self i)
    exact ⟨i,ia,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨singU,card_singleton _⟩,notIn⟩,
      fun B hB ib bf => missing B bf hB ib⟩
  have incidence (r : ℕ) (rr : r=2 ∨ r=3) : 3*(M 4).card≤
      (6-r).choose (4-r)*(M r).card := by
    have lower (A : Finset V) (hA : A∈M 4) : 3≤((M r).filter (fun B => B⊆A)).card := by
      obtain ⟨i,ia,_,ifree⟩ := witness A hA
      have full : (rankSupersets A {i} r).card=3 := by
        have A4 := (mem_powersetCard.mp (mem_sdiff.mp hA).1).2
        rw [card_rankSupersets _ _ _ (singleton_subset_iff.mpr ia) (by rw [card_singleton]; omega),
          A4,card_singleton]
        rcases rr with rfl|rfl <;> decide
      have sub : rankSupersets A {i} r ⊆ (M r).filter (fun B => B⊆A) := by
        intro B bm
        obtain ⟨bA,ib⟩ := mem_filter.mp bm
        obtain ⟨sub,bc⟩ := mem_powersetCard.mp bA
        have top := (mem_powersetCard.mp (mem_sdiff.mp hA).1).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sub.trans top,bc⟩,
          ifree B sub (singleton_subset_iff.mp ib)⟩,sub⟩
      exact full ▸ card_le_card sub
    have upper (B : Finset V) (hB : B∈M r) :
        ((M 4).filter (fun A => B⊆A)).card≤(6-r).choose (4-r) := by
      have sub : (M 4).filter (fun A => B⊆A)⊆rankSupersets U B 4 := by
        intro A aB
        obtain ⟨aM,bA⟩ := mem_filter.mp aB
        exact mem_filter.mpr ⟨(mem_sdiff.mp aM).1,bA⟩
      obtain ⟨bU,bR⟩ := mem_powersetCard.mp (mem_sdiff.mp hB).1
      have e := card_rankSupersets U B 4 bU (by omega)
      rw [hU,bR] at e
      exact (card_le_card sub).trans_eq e
    calc
      _ = ∑ _A∈M 4, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ A∈M 4, ((M r).filter (fun B => B⊆A)).card := sum_le_sum lower
      _ = ∑ B∈M r, ((M 4).filter (fun A => B⊆A)).card := two_way_card _ _
      _ ≤ ∑ _B∈M r, (6-r).choose (4-r) := sum_le_sum upper
      _ = _ := by simp [Nat.mul_comm]
  have lo2 : (M 4).card≤2*(M 2).card := by
    have w := incidence 2 (Or.inl rfl)
    change 3*(M 4).card≤6*(M 2).card at w
    omega
  have lo3 : (M 4).card≤(M 3).card := by
    have w := incidence 3 (Or.inr rfl)
    change 3*(M 4).card≤3*(M 3).card at w
    omega
  by_cases zero : (M 1).card=0
  · have empty : (M 4).card=0 := by
      by_contra! nz
      obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0<(M 4).card)
      obtain ⟨i,_,h, _⟩ := witness A hA
      have p := card_pos.mpr ⟨{i},h⟩
      omega
    omega
  by_cases single : (M 1).card=1
  swap
  · dsimp [loss]
    omega
  obtain ⟨I,only⟩ := card_eq_one.mp single
  have iM : I∈M 1 := only.symm ▸ mem_singleton_self _
  have ir := (mem_powersetCard.mp (mem_sdiff.mp iM).1).2
  obtain ⟨i,rfl⟩ := card_eq_one.mp ir
  have iU := singleton_subset_iff.mp ((mem_powersetCard.mp (mem_sdiff.mp iM).1).1)
  have unique (A : Finset V) (aM : A∈M 4) :
      i∈A ∧ ∀ B⊆A, i∈B → B∉F := by
    obtain ⟨j,ja,jmiss,jn⟩ := witness A aM
    have same : ({j}:Finset V)={i} := mem_singleton.mp (only ▸ jmiss)
    have ji : j=i := singleton_injective same
    exact ji ▸ ⟨ja,jn⟩
  let Star := rankSupersets U {i} 4
  have star10 : Star.card=10 := by
    change (rankSupersets U {i} 4).card=10
    rw [card_rankSupersets _ _ _ (singleton_subset_iff.mpr iU) (by simp),hU,card_singleton]
    decide
  have msub : M 4⊆Star := fun A aM => mem_filter.mpr
    ⟨(mem_sdiff.mp aM).1,singleton_subset_iff.mpr (unique A aM).1⟩
  have h10 : (M 4).card≤10 := (card_le_card msub).trans_eq star10
  by_cases few : (M 4).card≤7
  · dsimp [loss]
    omega
  have remain : (Star \ M 4).card≤2 := by
    have c := card_sdiff_of_subset msub
    rw [star10] at c
    omega
  have allStar (r : ℕ) (rr : r=2 ∨ r=3) : rankSupersets U {i} r⊆M r := by
    intro B bStar
    obtain ⟨bU,ib⟩ := mem_filter.mp bStar
    obtain ⟨sub,bR⟩ := mem_powersetCard.mp bU
    have hbi := singleton_subset_iff.mp ib
    refine mem_sdiff.mpr ⟨bU,?_⟩
    have hsup : (rankSupersets U B 4).card≥3 := by
      rw [card_rankSupersets U B 4 sub (by omega),hU,bR]
      rcases rr with rfl|rfl <;> decide
    by_contra! bF
    have ss : rankSupersets U B 4⊆Star \ M 4 := by
      intro A hit
      obtain ⟨aU,bA⟩ := mem_filter.mp hit
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨aU,ib.trans bA⟩,?_⟩
      intro aM
      exact (unique A aM).2 B bA hbi bF
    have cx := (card_le_card ss).trans remain
    omega
  have starPair : (rankSupersets U {i} 2).card=5 := by
    rw [card_rankSupersets _ _ _ (singleton_subset_iff.mpr iU) (by simp),hU,card_singleton]
    decide
  have starTriple : (rankSupersets U {i} 3).card=10 := by
    rw [card_rankSupersets _ _ _ (singleton_subset_iff.mpr iU) (by simp),hU,card_singleton]
    decide
  have m2 := starPair ▸ card_le_card (allStar 2 (Or.inl rfl))
  have m3 := starTriple ▸ card_le_card (allStar 3 (Or.inr rfl))
  omega

#print axioms card_rankSupersets
#print axioms six_optional_missing_budget
end UnionClosedBoundary
