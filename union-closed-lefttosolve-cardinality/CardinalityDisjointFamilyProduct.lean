import CardinalitySmall
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The entire product of two set families on disjoint supports. -/
def disjointFamilyProduct (G J : Finset (Finset V)) : Finset (Finset V) :=
  (G ×ˢ J).image (fun p => p.1∪p.2)

private theorem union_product_inj
    (G J : Finset (Finset V)) (U W : Finset V) (uw : Disjoint U W)
    (gu : ∀ A∈G,A⊆U) (jw : ∀ B∈J,B⊆W) :
    Set.InjOn (fun p : Finset V × Finset V => p.1∪p.2) (↑(G ×ˢ J) : Set (Finset V × Finset V)) := by
  intro p hp q hq eq
  obtain ⟨pG,pJ⟩ := mem_product.mp hp
  obtain ⟨qG,qJ⟩ := mem_product.mp hq
  change p.1∪p.2=q.1∪q.2 at eq
  have loc (A B : Finset V) (aG : A∈G) (bJ : B∈J) : (A∪B)∩U=A := by
    ext x
    constructor
    · intro h
      obtain ⟨ab,xU⟩ := mem_inter.mp h
      exact (mem_union.mp ab).resolve_right (fun b => Finset.disjoint_left.mp uw xU (jw B bJ b))
    · intro xA
      exact mem_inter.mpr ⟨mem_union_left _ xA,gu A aG xA⟩
  have other (A B : Finset V) (aG : A∈G) (bJ : B∈J) : (A∪B)∩W=B := by
    ext x
    constructor
    · intro h
      obtain ⟨ab,xW⟩ := mem_inter.mp h
      exact (mem_union.mp ab).resolve_left (fun a => Finset.disjoint_left.mp uw (gu A aG a) xW)
    · intro xB
      exact mem_inter.mpr ⟨mem_union_right _ xB,jw B bJ xB⟩
  apply Prod.ext
  · rw [←loc _ _ pG pJ,←loc _ _ qG qJ,eq]
  · rw [←other _ _ pG pJ,←other _ _ qG qJ,eq]

/-- The weighted score is a product term plus the ordinary membership
balance times the total weight on the other side. -/
theorem score_disjoint_family_product
    (G J : Finset (Finset V)) (U W : Finset V) (uw : Disjoint U W)
    (gu : ∀ A∈G,A⊆U) (jw : ∀ B∈J,B⊆W) (x : V) (xU : x∈U) :
    score (disjointFamilyProduct G J) x=(J.card:ℤ)*score G x+
      (∑ B∈J,(B.card:ℤ))*(∑ A∈G,if x∈A then (1:ℤ) else -1) := by
  classical
  unfold score disjointFamilyProduct
  rw [sum_image (union_product_inj G J U W uw gu jw),sum_product]
  let wt : ℤ := ∑ B∈J,(B.card:ℤ)
  have split (A : Finset V) (aG : A∈G) (B : Finset V) (bJ : B∈J) :
      contribution x (A∪B)=contribution x A+(B.card:ℤ)*(if x∈A then 1 else -1) := by
    have nB : x∉B := fun h => Finset.disjoint_left.mp uw xU (jw _ bJ h)
    have dis : Disjoint A B := uw.mono (gu A aG) (jw B bJ)
    by_cases h : x∈A
    · simp [contribution,h,card_union_of_disjoint dis]
    · simp [contribution,h,nB,card_union_of_disjoint dis]
      ring
  have calc1 (A : Finset V) (aG : A∈G) :
      (∑ B∈J,contribution x (A∪B))=(J.card:ℤ)*contribution x A+wt*(if x∈A then 1 else -1) := by
    rw [sum_congr rfl (split A aG),sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul]
  rw [sum_congr rfl calc1,sum_add_distrib,←mul_sum,←mul_sum]

/-- A point with both nonnegative weighted score and nonnegative
ordinary membership balance stays a weighted witness in a disjoint
product, regardless of the other family. -/
theorem score_nonnegative_disjoint_family_product
    (G J : Finset (Finset V)) (U W : Finset V) (uw : Disjoint U W)
    (gu : ∀ A∈G,A⊆U) (jw : ∀ B∈J,B⊆W) (x : V) (xU : x∈U)
    (weighted : 0≤score G x)
    (ordinary : 0≤∑ A∈G,if x∈A then (1:ℤ) else -1) :
    0≤score (disjointFamilyProduct G J) x := by
  rw [score_disjoint_family_product G J U W uw gu jw x xU]
  exact add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) weighted)
    (Int.mul_nonneg (sum_nonneg fun _ _ => Int.natCast_nonneg _) ordinary)

#print axioms score_disjoint_family_product
#print axioms score_nonnegative_disjoint_family_product

private theorem sum_nonnegative_one_empty_exception
    (G : Finset (Finset V)) (f : Finset V → ℤ)
    (f0 : -1≤f ∅) (positive : ∀ A∈G,A.Nonempty → 1≤f A)
    (ex : ∃ A∈G,A.Nonempty) : 0≤∑ A∈G,f A := by
  classical
  by_cases zero : (∅:Finset V)∈G
  · obtain ⟨A,aG,hn⟩ := ex
    have hA : A∈G.erase ∅ := mem_erase.mpr ⟨nonempty_iff_ne_empty.mp hn,aG⟩
    have point : f A≤∑ B∈G.erase ∅,f B := by
      apply single_le_sum _ hA
      intro B b
      obtain ⟨ne,bG⟩ := mem_erase.mp b
      have h := positive B bG (nonempty_iff_ne_empty.mpr ne)
      omega
    have pos := positive A aG hn
    rw [←sum_erase_add _ _ zero]
    omega
  apply sum_nonneg
  intro A aG
  have h := positive A aG (nonempty_iff_ne_empty.mpr (fun e => zero (e ▸ aG)))
  omega

/-- A factor consisting of the empty set and nonempty members with a
common point gives a witness in every disjoint product with that factor. -/
theorem score_nonnegative_product_of_common_point
    (G J : Finset (Finset V)) (U W : Finset V) (uw : Disjoint U W)
    (gu : ∀ A∈G,A⊆U) (jw : ∀ B∈J,B⊆W) (x : V) (xU : x∈U)
    (every : ∀ A∈G,A.Nonempty → x∈A) (a : ∃ A∈G,A.Nonempty) :
    0≤score (disjointFamilyProduct G J) x := by
  apply score_nonnegative_disjoint_family_product G J U W uw gu jw x xU
  · unfold score
    refine sum_nonnegative_one_empty_exception G (contribution x) ?_ ?_ a
    · simp [contribution]
    · intro A h hn
      have n := card_pos.mpr hn
      simp [contribution,every A h hn]
      omega
  · refine sum_nonnegative_one_empty_exception G (fun A => if x∈A then 1 else -1) ?_ ?_ a
    · simp
    · intro A h hn
      simp [every A h hn]

#print axioms score_nonnegative_product_of_common_point
end UnionClosedBoundary
