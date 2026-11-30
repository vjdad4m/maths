import CardinalityGateSecondMoment

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Three untied gates suffice if, in each fiber containing the
empty trace, the two-point traces are at least as numerous as the
singletons. The full anchor pays for the remaining constant costs. -/
theorem cardinalityWeighted_three_gates_balanced_empty
    (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) (gcard : G.card=3)
    (tF : T∈F) (cl : ∀ A∈F,∀ D∈F,A∪D∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (paid : ∀ B∈F.image (fun A => A∪T), B\T∈F →
      let E := (completionFiber F T B).erase B
      (E.filter (fun A => (A∩G).card=1)).card ≤
        (E.filter (fun A => (A∩G).card=2)).card) :
    ∃ x∈G,0≤score F x := by
  classical
  have total : 0≤∑ x∈G,score F x := by
    rw [show (∑ x∈G,score F x)=
        ∑ B∈F.image (fun A => A∪T),∑ A∈completionFiber F T B,memberBlockScore G A by
      unfold score
      rw [sum_comm]
      change (∑ A∈F,memberBlockScore G A)=_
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
    let L := E.filter (fun A => (A∩G).card=1)
    let R := B\T
    let P := E.filter (fun A => (A∩G).card=2)
    have extPart (A : Finset V) (a : A∈E) : A\T=R := by
      have eq := (mem_filter.mp (mem_erase.mp a).2).2
      ext x
      simp only [R,←eq,mem_sdiff,mem_union]
      tauto
    have interPart (A : Finset V) (a : A∈E) : A∩T=A∩G := by
      obtain ⟨ne,h⟩ := mem_erase.mp a
      obtain ⟨aF,eq⟩ := mem_filter.mp h
      have s := (small A aF).resolve_right (fun sub => ne ((union_eq_left.mpr sub).symm.trans eq))
      ext x
      exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,s h⟩,
        fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,gT (mem_inter.mp h).2⟩⟩
    have cap : L.card≤3 := by
      let f (A : Finset V) := A∩G
      let K := G.image (fun x => ({x}:Finset V))
      have path : ∀ A∈L, f A∈K := by
        intro A a
        obtain ⟨x,e⟩ := card_eq_one.mp (mem_filter.mp a).2
        have xG : x∈G := (mem_inter.mp (show x∈A∩G by rw [e]; simp)).2
        exact mem_image.mpr ⟨x,xG,e.symm⟩
      have inj : Set.InjOn f (↑L : Set (Finset V)) := by
        intro A a B bb h
        have aa : A∈E := (mem_filter.mp a).1
        have ab : B∈E := (mem_filter.mp bb).1
        have h₁ := (extPart A aa).trans (extPart B ab).symm
        have h₂ : A∩T=B∩T := (interPart A aa).trans (h.trans (interPart B ab).symm)
        ext x
        by_cases t : x∈T
        · have hz : x∈A∩T ↔ x∈B∩T := by rw [h₂]
          simpa [t] using hz
        · have hz : x∈A\T ↔ x∈B\T := by rw [h₁]
          simpa [t] using hz
      exact (card_le_card_of_injOn f path inj).trans
        (show K.card≤3 from (card_image_le (s:=G)).trans gcard.le)
    let low (A : Finset V) : ℤ :=
      (if A=R then -3*((R.card:ℤ)+1) else 0) +
      (if (A∩G).card=1 then -((R.card:ℤ)+3) else 0) +
      (if (A∩G).card=2 then (R.card:ℤ)+1 else 0)
    have disR : R∩G=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x h
      exact (mem_sdiff.mp (mem_inter.mp h).1).2 (gT (mem_inter.mp h).2)
    have lower (A : Finset V) (a : A∈E) : low A≤memberBlockScore G A := by
      have e := interPart A a
      have ac : A.card=R.card+(A∩G).card := by
        rw [←extPart A a,←e,card_sdiff_add_card_inter]
      by_cases empty : (A∩G).card=0
      · have ar : A=R := by
          have a0 := card_eq_zero.mp empty
          ext x
          have eq := extPart A a
          have ht : A∩T=∅ := e.trans a0
          constructor
          · intro xA
            have xn : x∉T := by
              intro t
              have h := mem_inter.mpr ⟨xA,t⟩
              rw [ht] at h
              exact notMem_empty x h
            exact eq ▸ mem_sdiff.mpr ⟨xA,xn⟩
          · intro xR
            exact (mem_sdiff.mp (eq.symm ▸ xR)).1
        rw [ar,memberBlockScore_formula,disR,card_empty,gcard]
        simp [low,disR]
        omega
      have ne : A≠R := by
        intro h
        exact empty (by rw [h,disR,card_empty])
      by_cases one : (A∩G).card=1
      · rw [memberBlockScore_formula,ac,one,gcard,Nat.cast_add]
        simp [low,ne,one]
        omega
      by_cases two : (A∩G).card=2
      · rw [memberBlockScore_formula,ac,two,gcard,Nat.cast_add]
        simp [low,ne,two]
        omega
      · simpa [low,ne,one,two] using memberBlockScore_nonnegative_of_majority G A (by omega)
    have eSum : (∑ A∈E,if A=R then -3*((R.card:ℤ)+1) else 0) =
        (if R∈E then -3*((R.card:ℤ)+1) else 0) := sum_ite_eq' _ _ _
    have oSum : (∑ A∈E,if (A∩G).card=1 then -((R.card:ℤ)+3) else 0) =
        -((R.card:ℤ)+3)*(L.card:ℤ) := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      ring
    have pSum : (∑ A∈E,if (A∩G).card=2 then (R.card:ℤ)+1 else 0) =
        ((R.card:ℤ)+1)*(P.card:ℤ) := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      ring
    have sumlow : (∑ A∈E,low A) =
        (if R∈E then -3*((R.card:ℤ)+1) else 0)-((R.card:ℤ)+3)*(L.card:ℤ)+
          ((R.card:ℤ)+1)*(P.card:ℤ) := by
      unfold low
      rw [sum_add_distrib,sum_add_distrib,eSum,oSum,pSum]
      ring
    have rest := sum_le_sum lower
    rw [sumlow] at rest
    have bc : B.card=R.card+T.card := by
      have h := card_sdiff_add_card_inter B T
      rw [inter_eq_right.mpr bt] at h
      exact h.symm
    have full : memberBlockScore G B=3*((R.card:ℤ)+(T.card:ℤ)) := by
      rw [memberBlockScore_formula,inter_eq_right.mpr (gT.trans bt),gcard,bc,Nat.cast_add]
      ring
    have scale := Int.mul_le_mul_of_nonneg_left
      (show (L.card:ℤ)≤3 by omega) (show (0:ℤ)≤(R.card:ℤ)+3 by omega)
    have tc : 3≤T.card := gcard ▸ card_le_card gT
    change 0≤∑ A∈S,memberBlockScore G A
    rw [←sum_erase_add S _ bS,full]
    change 0≤(∑ A∈E,memberBlockScore G A)+_
    by_cases re : R∈E
    · rw [if_pos re] at rest
      have rF := (mem_filter.mp (mem_erase.mp re).2).1
      have n := paid B b rF
      change L.card≤P.card at n
      have pScale := Int.mul_le_mul_of_nonneg_left
        (show (L.card:ℤ)≤(P.card:ℤ) by omega)
        (show (0:ℤ)≤(R.card:ℤ)+1 by omega)
      ring_nf at rest pScale ⊢
      omega
    · rw [if_neg re] at rest
      have pos := Int.mul_nonneg (show (0:ℤ)≤(R.card:ℤ)+1 by omega)
        (Int.natCast_nonneg P.card)
      ring_nf at rest scale pos ⊢
      omega
  by_contra! none
  exact (not_lt_of_ge total) (sum_neg (fun x xg => none x xg) (card_pos.mp (by omega)))

/-- In particular, three untied gates suffice when the anchor hits
every member; all three singleton traces may occur. -/
theorem cardinalityWeighted_three_gates_hitting
    (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) (gcard : G.card=3)
    (tF : T∈F) (cl : ∀ A∈F,∀ D∈F,A∪D∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (hit : ∀ A∈F, (A∩T).Nonempty) :
    ∃ x∈G,0≤score F x := by
  refine cardinalityWeighted_three_gates_balanced_empty F T G gT gcard tF cl small ?_
  intro B _ he
  exfalso
  obtain ⟨x,h⟩ := hit (B\T) he
  exact (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_inter.mp h).2

#print axioms cardinalityWeighted_three_gates_balanced_empty
#print axioms cardinalityWeighted_three_gates_hitting
end UnionClosedBoundary
