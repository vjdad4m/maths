import CardinalitySmall
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The contribution of a single member, summed across a chosen block. -/
def memberBlockScore (U A : Finset V) : ℤ := ∑ x∈U,contribution x A

theorem memberBlockScore_formula (U A : Finset V) :
    memberBlockScore U A=
      (2*((A∩U).card:ℤ)-(U.card:ℤ))*(A.card:ℤ)-((U.card:ℤ)-((A∩U).card:ℤ)) := by
  classical
  have e : U.filter (fun x => x∈A)=A∩U := by
    ext x
    simp only [mem_filter,mem_inter]
    exact and_comm
  unfold memberBlockScore
  calc
    _ = ∑ x∈U,((2*(A.card:ℤ)+1)*(if x∈A then (1:ℤ) else 0)-((A.card:ℤ)+1)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : x∈A <;> simp [contribution,h] <;> omega
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum,sum_boole,e,sum_const,nsmul_eq_mul]
      ring

theorem memberBlockScore_nonnegative_of_majority (U A : Finset V)
    (more : U.card+1≤2*(A∩U).card) : 0≤memberBlockScore U A := by
  rw [memberBlockScore_formula]
  have rr : ((A∩U).card:ℤ)≤(A.card:ℤ) := by
    exact_mod_cast card_le_card (inter_subset_left : A∩U⊆A)
  have moreZ : (U.card:ℤ)+1≤2*((A∩U).card:ℤ) := by exact_mod_cast more
  have e :
      (2*((A∩U).card:ℤ)-(U.card:ℤ))*(A.card:ℤ)-((U.card:ℤ)-((A∩U).card:ℤ)) =
        ((A.card:ℤ)-((A∩U).card:ℤ)) +
        (2*((A∩U).card:ℤ)-(U.card:ℤ)-1)*(A.card:ℤ) +
        (2*((A∩U).card:ℤ)-(U.card:ℤ)) := by ring
  have h := Int.mul_nonneg (show 0≤2*((A∩U).card:ℤ)-(U.card:ℤ)-1 by omega)
    (Int.natCast_nonneg A.card)
  rw [e]
  omega

private theorem memberBlockScore_pair_nonnegative (U R : Finset V) (uN : U.Nonempty)
    (d : Disjoint R U) : 0≤memberBlockScore U R+memberBlockScore U (R∪U) := by
  have eq : R∩U=∅ := Finset.disjoint_iff_inter_eq_empty.mp d
  have cap : (R∪U)∩U=U := inter_eq_right.mpr subset_union_right
  rw [memberBlockScore_formula,memberBlockScore_formula,eq,cap,card_union_of_disjoint d]
  simp only [card_empty,Nat.cast_zero,Nat.cast_add]
  have p : 0<(U.card:ℤ) := by exact_mod_cast card_pos.mpr uN
  have e :
      (2*(0:ℤ)-(U.card:ℤ))*(R.card:ℤ)-((U.card:ℤ)-0)+
      ((2*(U.card:ℤ)-(U.card:ℤ))*((R.card:ℤ)+(U.card:ℤ))-((U.card:ℤ)-(U.card:ℤ))) =
      (U.card:ℤ)*((U.card:ℤ)-1) := by ring
  rw [e]
  exact Int.mul_nonneg p.le (by omega)

/-- If touching members contribute a nonnegative sum on a designated
member of a union-closed family, pairing each disjoint member with
its union with the designated member gives a witness in the block. -/
theorem cardinalityWeighted_member_block_pairing
    (F : Finset (Finset V)) (U : Finset V) (uF : U∈F) (uN : U.Nonempty)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (loc : ∀ A∈F, ¬Disjoint A U → 0≤memberBlockScore U A) :
    ∃ x∈U, 0≤score F x := by
  classical
  let D := F.filter (fun A => Disjoint A U)
  let T := F.filter (fun A => ¬Disjoint A U)
  let L := D.image (fun A => A∪U)
  have inc : L⊆T := by
    intro A h
    obtain ⟨R,r,rfl⟩ := mem_image.mp h
    obtain ⟨rF,_⟩ := mem_filter.mp r
    refine mem_filter.mpr ⟨cl R rF U uF,?_⟩
    intro not
    obtain ⟨x,xu⟩ := uN
    exact Finset.disjoint_left.mp not (mem_union_right _ xu) xu
  have inj : Set.InjOn (fun A : Finset V => A∪U) (↑D : Set (Finset V)) := by
    intro A a B b eq
    have aa := (mem_filter.mp a).2
    have bb := (mem_filter.mp b).2
    have liftA : (A∪U)\U=A := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,not⟩ => h.resolve_right not,
        fun h => ⟨Or.inl h,fun xu => Finset.disjoint_left.mp aa h xu⟩⟩
    have liftB : (B∪U)\U=B := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,not⟩ => h.resolve_right not,
        fun h => ⟨Or.inl h,fun xu => Finset.disjoint_left.mp bb h xu⟩⟩
    change A∪U=B∪U at eq
    rw [←liftA,←liftB,eq]
  have rest :
      (∑ A∈L,memberBlockScore U A)≤∑ A∈T,memberBlockScore U A :=
    sum_le_sum_of_subset_of_nonneg inc (fun A a _ => loc A (mem_filter.mp a).1 (mem_filter.mp a).2)
  have paired : 0≤(∑ A∈D,memberBlockScore U A)+(∑ A∈L,memberBlockScore U A) := by
    unfold L
    rw [sum_image inj,←sum_add_distrib]
    apply sum_nonneg
    intro A a
    exact memberBlockScore_pair_nonnegative U A uN (mem_filter.mp a).2
  have total : (∑ A∈D,memberBlockScore U A)+(∑ A∈T,memberBlockScore U A)=
      ∑ A∈F,memberBlockScore U A := sum_filter_add_sum_filter_not F _ _
  have nonneg : 0≤∑ x∈U,score F x := by
    unfold score
    rw [sum_comm]
    change 0≤∑ A∈F,memberBlockScore U A
    rw [←total]
    omega
  by_contra! h
  have neg := sum_neg (fun x xu => h x xu) uN
  exact (not_lt_of_ge nonneg) neg

/-- A member on which every nonempty trace is a strict majority
contains a weighted witness. The other members may cross its boundary;
no factorization or bound on the ground set is required. -/
theorem cardinalityWeighted_member_strict_majority_traces
    (F : Finset (Finset V)) (U : Finset V) (uF : U∈F) (uN : U.Nonempty)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (loc : ∀ A∈F,(A∩U).Nonempty → U.card+1≤2*(A∩U).card) :
    ∃ x∈U, 0≤score F x := by
  apply cardinalityWeighted_member_block_pairing F U uF uN cl
  intro A a nd
  have non : (A∩U).Nonempty := nonempty_iff_ne_empty.mpr
    (fun e => nd (Finset.disjoint_iff_inter_eq_empty.mpr e))
  exact memberBlockScore_nonnegative_of_majority U A (loc A a non)

#print axioms cardinalityWeighted_member_block_pairing
#print axioms cardinalityWeighted_member_strict_majority_traces
end UnionClosedBoundary
