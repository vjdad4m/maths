import CardinalityCompletionBudget

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- An arbitrary even set of hubs works if every nonempty anchor-trace
contains at least half the hubs, and each completion class has at most
twice the anchor size minus two exact-half members. -/
theorem cardinalityWeighted_even_hub_budget
    (F : Finset (Finset V)) (T U : Finset V) (k : ℕ)
    (kpos : 0<k) (even : U.card=2*k) (uT : U⊆T) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (half : ∀ A∈F,(A∩T).Nonempty → k≤(A∩U).card)
    (count : ∀ B∈F.image (fun A => A∪T),
      ((completionFiber F T B).filter (fun A => (A∩U).card=k)).card+2≤2*T.card) :
    ∃ z∈U,0≤score F z := by
  classical
  have uN : U.Nonempty := card_pos.mp (by omega)
  have evZ : (U.card:ℤ)=2*(k:ℤ) := by exact_mod_cast even
  have total : 0≤∑ z∈U,score F z := by
    rw [show (∑ z∈U,score F z)=
        ∑ B∈F.image (fun A => A∪T),∑ A∈completionFiber F T B,memberBlockScore U A by
      unfold score
      rw [sum_comm]
      change (∑ A∈F,memberBlockScore U A)=_
      symm
      exact sum_fiberwise_of_maps_to (fun _ a => mem_image_of_mem _ a) _]
    apply sum_nonneg
    intro B b
    obtain ⟨D,dF,de⟩ := mem_image.mp b
    have bt : T⊆B := de ▸ subset_union_right
    have bF : B∈F := de ▸ cl D dF T tF
    let S := completionFiber F T B
    have bS : B∈S := mem_filter.mpr ⟨bF,union_eq_left.mpr bt⟩
    let E := S.erase B
    let L := E.filter (fun A => (A∩U).card=k)
    let R := B\T
    have bc : B.card=R.card+T.card := by
      have h := card_sdiff_of_subset bt
      change R.card=B.card-T.card at h
      have q := card_le_card bt
      omega
    have cnt := count B b
    change (S.filter (fun A => (A∩U).card=k)).card+2≤2*T.card at cnt
    have leL : L.card≤(S.filter (fun A => (A∩U).card=k)).card := by
      apply card_le_card
      intro A a
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp a).1).2,(mem_filter.mp a).2⟩
    have scaled := Int.mul_le_mul_of_nonneg_left
      (show (L.card:ℤ)+2≤2*(T.card:ℤ) by omega) (Int.natCast_nonneg k)
    let low (A : Finset V) : ℤ :=
      (if A=R then -(2*(k:ℤ))*((R.card:ℤ)+1) else 0) +
      (if (A∩U).card=k then -(k:ℤ) else 0)
    have lower (A : Finset V) (a : A∈E) : low A≤memberBlockScore U A := by
      obtain ⟨aF,eq⟩ := mem_filter.mp (mem_erase.mp a).2
      by_cases zero : (A∩T) = ∅
      · have eqR : A=R := by
          ext x
          change x∈A ↔ x∈B\T
          rw [←eq]
          have excl : ¬(x∈A ∧ x∈T) := by
            intro h
            have hh := mem_inter.mpr h
            rw [zero] at hh
            exact notMem_empty x hh
          simp only [mem_sdiff,mem_union]
          tauto
        have au : A∩U=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x xh
          obtain ⟨xa,xu⟩ := mem_inter.mp xh
          have h := mem_inter.mpr ⟨xa,uT xu⟩
          rw [zero] at h
          exact notMem_empty x h
        have kn : 0≠k := by omega
        rw [eqR] at au
        rw [eqR,memberBlockScore_formula,au,card_empty,evZ]
        simp [low,au,kn]
        ring_nf
        exact le_refl _
      · have aR : A≠R := by
          intro er
          apply zero
          rw [er]
          apply eq_empty_iff_forall_notMem.mpr
          intro x h
          exact (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_inter.mp h).2
        have h := half A aF (nonempty_iff_ne_empty.mpr zero)
        by_cases e : (A∩U).card=k
        · rw [memberBlockScore_formula,e,evZ]
          simp only [low,if_neg aR,if_pos e,zero_add]
          ring_nf
          exact le_refl _
        · simpa only [low,if_neg aR,if_neg e,add_zero] using
            memberBlockScore_nonnegative_of_majority U A (by omega)
    have lowSum : -(2*(k:ℤ))*((R.card:ℤ)+1)-(k:ℤ)*(L.card:ℤ) ≤ ∑ A∈E,low A := by
      have emptySum : -(2*(k:ℤ))*((R.card:ℤ)+1) ≤
          ∑ A∈E, if A=R then -(2*(k:ℤ))*((R.card:ℤ)+1) else 0 := by
        rw [sum_ite_eq']
        split
        · exact le_refl _
        · exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      have halfSum : (∑ A∈E,if (A∩U).card=k then -(k:ℤ) else 0)=-(k:ℤ)*(L.card:ℤ) := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        ring
      unfold low
      rw [sum_add_distrib,halfSum]
      ring_nf at emptySum ⊢
      omega
    have rest := lowSum.trans (sum_le_sum lower)
    have full : memberBlockScore U B=2*(k:ℤ)*((R.card:ℤ)+(T.card:ℤ)) := by
      have bu : U⊆B := uT.trans bt
      rw [memberBlockScore_formula,inter_eq_right.mpr bu,evZ,bc,Nat.cast_add]
      ring
    change 0≤∑ A∈S,memberBlockScore U A
    rw [←sum_erase_add S _ bS,full]
    change 0≤(∑ A∈E,memberBlockScore U A)+_
    ring_nf at scaled rest ⊢
    omega
  by_contra! none
  exact (not_lt_of_ge total) (sum_neg (fun x xu => none x xu) uN)

#print axioms cardinalityWeighted_even_hub_budget
end UnionClosedBoundary
