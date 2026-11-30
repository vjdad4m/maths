import CardinalityNineSexticPairGeometry
import CardinalityNineNoSexticCounts

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The complements of seven-sets are edges. An unmarked vertex is in at
most one such edge: two different seven-sets omitting that vertex would
generate the missing eight-set. -/
theorem nine_seven_octic_count_budget (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let e := (F.filter (fun A => A.card = 7)).card
    let o := (F.filter (fun A => A.card = 8)).card
    e ≤ Nat.choose o 2 + (9-o) := by
  classical
  let X := U.filter (fun x => U.erase x ∈ F)
  let E := F.filter (fun A => A.card = 7)
  let Good := E.filter (fun A => U \ A ⊆ X)
  let Bad := E.filter (fun A => ¬ U \ A ⊆ X)
  have xe : X.card = (F.filter (fun A => A.card = 8)).card := marked_octic_card F U hU hsub
  have xU : X ⊆ U := filter_subset _ _
  have eInfo (A : Finset V) (ha : A ∈ E) : A ∈ F ∧ A.card = 7 := mem_filter.mp ha
  have gcap : Good.card ≤ Nat.choose X.card 2 := by
    have eq : (Good.image (fun A => U \ A)).card = Good.card := by
      apply card_image_of_injOn
      intro A ha B hb he
      have eA := hsub _ (eInfo _ (mem_filter.mp ha).1).1
      have eB := hsub _ (eInfo _ (mem_filter.mp hb).1).1
      have c := congrArg (fun S : Finset V => U \ S) he
      rwa [Finset.sdiff_sdiff_eq_self eA,Finset.sdiff_sdiff_eq_self eB] at c
    have sub : Good.image (fun A => U \ A) ⊆ X.powersetCard 2 := by
      intro A ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      obtain ⟨hE,mark⟩ := mem_filter.mp hB
      obtain ⟨bf,br⟩ := eInfo _ hE
      refine mem_powersetCard.mpr ⟨mark,?_⟩
      rw [card_sdiff_of_subset (hsub _ bf),hU,br]
    have h := card_le_card sub
    rwa [eq,card_powersetCard] at h
  let K (A : Finset V) := (U \ A) \ X
  have sep : ((↑Bad : Set (Finset V))).PairwiseDisjoint K := by
    intro A hA B hB ne
    obtain ⟨af,ar⟩ := eInfo _ (mem_filter.mp hA).1
    obtain ⟨bf,br⟩ := eInfo _ (mem_filter.mp hB).1
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨xuA,xX⟩ := mem_sdiff.mp hxA
    obtain ⟨xu,xa⟩ := mem_sdiff.mp xuA
    have xb : x ∉ B := (mem_sdiff.mp (mem_sdiff.mp hxB).1).2
    have s : A ∪ B ⊆ U.erase x := by
      intro y hy
      refine mem_erase.mpr ⟨?_,union_subset (hsub _ af) (hsub _ bf) hy⟩
      intro e
      have p : x ∈ A ∪ B := e ▸ hy
      exact (mem_union.mp p).elim xa xb
    have lo : 8 ≤ (A ∪ B).card := by
      by_contra! h
      have eqA : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
      have eqB : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact ne (eqA.trans eqB.symm)
    have sz : (U.erase x).card = 8 := by rw [card_erase_of_mem xu,hU]
    have eq : A ∪ B = U.erase x := eq_of_subset_of_card_le s (by omega)
    exact xX (mem_filter.mpr ⟨xu,eq ▸ hu _ af _ bf⟩)
  have bcap : Bad.card ≤ 9-X.card := by
    have covered : Bad.biUnion K ⊆ U \ X := by
      intro x hx
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ha).1).1,(mem_sdiff.mp ha).2⟩
    have bound := card_le_card covered
    rw [card_sdiff_of_subset xU,hU,card_biUnion sep] at bound
    have low (A : Finset V) (ha : A ∈ Bad) : 1 ≤ (K A).card := by
      obtain ⟨x,hx,hn⟩ := not_subset.mp (mem_filter.mp ha).2
      exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
    have z := sum_le_sum low
    change (∑ _ ∈ Bad, (1 : ℕ)) ≤ ∑ A ∈ Bad, (K A).card at z
    rw [sum_const,nsmul_eq_mul,mul_one] at z
    exact z.trans bound
  have count := card_filter_add_card_filter_not (s := E) (fun A => U \ A ⊆ X)
  change Good.card+Bad.card=E.card at count
  have st : E.card ≤ Nat.choose X.card 2+(9-X.card) := by omega
  rwa [xe] at st

/-- When there are at least nine seven-sets, at least two octics,
and no sextic, the high ranks already pay for every lower member. -/
theorem cardinalityWeighted_nine_no_six_many_sevens
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noS : ∀ A ∈ F, A.card ≠ 6)
    (E9 : 9 ≤ (F.filter (fun A => A.card = 7)).card)
    (O2 : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  let e := (F.filter (fun A => A.card = 7)).card
  let o := (F.filter (fun A => A.card = 8)).card
  have ho : 3 ≤ o := by
    by_contra! k
    have q : o = 2 := by change 2 ≤ o at O2; omega
    have b : e ≤ Nat.choose o 2+(9-o) := nine_seven_octic_count_budget F U hU hsub hu
    rw [q] at b
    change e ≤ 8 at b
    change 9 ≤ e at E9
    omega
  apply cardinalityWeighted_nine_no_six_with_high_credit F U htop hU hsub hu hmin noS
  change 439 ≤ 33*e+55*o
  change 9 ≤ e at E9
  omega

#print axioms nine_seven_octic_count_budget
#print axioms cardinalityWeighted_nine_no_six_many_sevens
end UnionClosedBoundary
