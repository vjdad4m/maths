import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Sum of the representatives' contributions from one fiber pattern.
The outside footprint contributes to the size but contains no representative. -/
def blockFiberWeight {n : ℕ} (sizes : Fin n → ℕ) (r : ℕ) (P : Finset (Fin n)) : ℤ :=
  let k : ℤ := ↑(r + ∑ i ∈ P, sizes i)
  ∑ i : Fin n, if i∈P then k else -(k+1)

private def anchorTag {n : ℕ} (p : Fin n → V) (A : Finset V) : Finset (Fin n) :=
  univ.filter (fun i => p i∈A)

private theorem anchorTag_union {n : ℕ} (p : Fin n → V) (A B : Finset V) :
    anchorTag p (A∪B)=anchorTag p A∪anchorTag p B := by
  ext i
  simp [anchorTag]

/-- If a family contains the union of complete tied blocks, each fiber over the
outside points is union-closed and contains the full block pattern. A uniform
nonnegative score sum on such fibers implies a witness in the original family. -/
theorem cardinalityWeighted_block_fibers
    {n : ℕ} (npos : 0<n) (F : Finset (Finset V)) (U : Finset V)
    (blocks : Fin n → Finset V) (p : Fin n → V)
    (representative : ∀ i, p i∈blocks i)
    (pair : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (tied : ∀ A∈F, ∀ i, ∀ x∈blocks i, x∈A ↔ p i∈A)
    (anchor : (univ.biUnion blocks)∈F)
    (subU : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (rcap : ℕ) (outsideBound : (U \ univ.biUnion blocks).card≤rcap)
    (fiberBound : ∀ r≤rcap, ∀ H : Finset (Finset (Fin n)),
      (univ : Finset (Fin n))∈H →
      (∀ A∈H,∀ B∈H,A∪B∈H) →
      0≤∑ Q∈H, blockFiberWeight (fun i => (blocks i).card) r Q) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  let K : Finset V := univ.biUnion blocks
  let outside (A : Finset V) := A \ K
  let weight (A : Finset V) : ℤ := ∑ i : Fin n, contribution (p i) A
  have blockSub (i : Fin n) : blocks i⊆K := by
    intro x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have decomp (A : Finset V) (aF : A∈F) : A=outside A∪(anchorTag p A).biUnion blocks := by
    ext x
    constructor
    · intro xA
      by_cases xK : x∈K
      · obtain ⟨i,_,hx⟩ := mem_biUnion.mp xK
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr
          ⟨mem_univ _,(tied A aF i x hx).mp xA⟩,hx⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨xA,xK⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · exact (mem_sdiff.mp h).1
      · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
        exact (tied A aF i x hx).mpr (mem_filter.mp hi).2
  have card_eq (A : Finset V) (aF : A∈F) :
      A.card=(outside A).card+∑ i∈anchorTag p A,(blocks i).card := by
    have d : Disjoint (outside A) ((anchorTag p A).biUnion blocks) := by
      apply Finset.disjoint_left.mpr
      intro x xO xB
      obtain ⟨i,_,xi⟩ := mem_biUnion.mp xB
      exact (mem_sdiff.mp xO).2 (blockSub i xi)
    calc
      A.card = (outside A∪(anchorTag p A).biUnion blocks).card := congrArg card (decomp A aF)
      _ = _ := by
        rw [card_union_of_disjoint d,card_biUnion]
        intro i _ j _ ij
        exact pair i j ij
  have weight_eq (A : Finset V) (aF : A∈F) :
      weight A=blockFiberWeight (fun i => (blocks i).card) (outside A).card (anchorTag p A) := by
    unfold weight blockFiberWeight
    rw [←card_eq A aF]
    apply sum_congr rfl
    intro i _
    by_cases h : p i∈A
    · simp [contribution,anchorTag,h]
    · simp [contribution,anchorTag,h]
      omega
  have outUnion (A B : Finset V) : outside (A∪B)=outside A∪outside B := by
    ext x
    simp only [outside,mem_sdiff,mem_union]
    tauto
  have outK : outside K=∅ := by simp [outside]
  have slice (R : Finset V) (rI : R∈F.image outside) :
      0≤∑ A∈F.filter (fun A => outside A=R),weight A := by
    let G := F.filter (fun A => outside A=R)
    let H := G.image (anchorTag p)
    obtain ⟨B,bF,bR⟩ := mem_image.mp rI
    have W (a : Finset V) (h : a∈G) : a∈F ∧ outside a=R := mem_filter.mp h
    have un : (univ : Finset (Fin n))∈H := by
      refine mem_image.mpr ⟨B∪K,mem_filter.mpr ⟨hu B bF K anchor,?_⟩,?_⟩
      · rw [outUnion,bR,outK,union_empty]
      · ext i
        simp only [anchorTag,mem_filter,mem_univ,true_and,mem_union,iff_true]
        exact Or.inr (blockSub i (representative i))
    have cl : ∀ A∈H,∀ B∈H,A∪B∈H := by
      intro a ha b hb
      obtain ⟨A,aG,rfl⟩ := mem_image.mp ha
      obtain ⟨B,bG,rfl⟩ := mem_image.mp hb
      refine mem_image.mpr ⟨A∪B,mem_filter.mpr ⟨hu A (W A aG).1 B (W B bG).1,?_⟩,
        anchorTag_union p A B⟩
      rw [outUnion,(W A aG).2,(W B bG).2,union_self]
    have bound : R.card≤rcap := by
      have s : outside B⊆U\K := by
        intro x h
        exact mem_sdiff.mpr ⟨subU B bF (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
      exact bR ▸ (card_le_card s).trans outsideBound
    have inj : Set.InjOn (anchorTag p) G := by
      intro A aG B bG eq
      rw [decomp A (W A aG).1,decomp B (W B bG).1,(W A aG).2,(W B bG).2,eq]
    change 0≤∑ A∈G,weight A
    have sum_eq : (∑ A∈G,weight A)=∑ a∈H,blockFiberWeight (fun i => (blocks i).card) R.card a := by
      rw [show H=G.image (anchorTag p) by rfl,sum_image inj]
      apply sum_congr rfl
      intro A aG
      rw [weight_eq A (W A aG).1,(W A aG).2]
    rw [sum_eq]
    exact fiberBound R.card bound H un cl
  have nonnegative : 0≤∑ A∈F,weight A := by
    rw [←sum_fiberwise_of_maps_to (t:=F.image outside) (fun A aF => mem_image_of_mem _ aF) weight]
    exact sum_nonneg slice
  have tot : (∑ i : Fin n,score F (p i))=(∑ A∈F,weight A) := by
    unfold score weight
    exact sum_comm
  rw [←tot] at nonnegative
  by_contra! fail
  have bad (i : Fin n) : score F (p i)<0 :=
    lt_of_not_ge (fun h => (not_le_of_gt (fail (p i))) ((score_nonneg_iff F (p i)).mp h))
  have strict : (∑ i : Fin n,score F (p i))<0 :=
    sum_neg (fun i _ => bad i) ⟨⟨0,npos⟩,mem_univ _⟩
  exact (not_lt_of_ge nonnegative) strict

#print axioms cardinalityWeighted_block_fibers
end UnionClosedBoundary
