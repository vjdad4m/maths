import CardinalityPointTraceDecomposition

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The weighted score is the ordinary balance, plus one ordinary
balance in each fiber containing a different point. -/
theorem score_eq_sum_conditioned_balances
    (F : Finset (Finset V)) (T : Finset V) (x : V)
    (sub : ∀ A∈F,A⊆T) :
    score F x=ordinaryBalance F x+
      ∑ y∈T.erase x,ordinaryBalance (F.filter (fun A => y∈A)) x := by
  classical
  let s (A : Finset V) := if x∈A then (1:ℤ) else -1
  have point (A : Finset V) (a : A∈F) :
      contribution x A=s A+∑ y∈T.erase x,if y∈A then s A else 0 := by
    have hits : (T.erase x).filter (fun y => y∈A)=A.erase x := by
      ext y
      simp only [mem_filter,mem_erase]
      exact ⟨fun ⟨⟨n,_⟩,yA⟩ => ⟨n,yA⟩,fun ⟨n,yA⟩ => ⟨⟨n,sub A a yA⟩,yA⟩⟩
    rw [←sum_filter,hits,sum_const,nsmul_eq_mul]
    by_cases h : x∈A
    · have e := card_erase_add_one h
      simp only [contribution,s,if_pos h,mul_one]
      omega
    · simp [contribution,s,h]
      omega
  unfold score ordinaryBalance
  change (∑ A∈F,contribution x A)=
    (∑ A∈F,s A)+∑ y∈T.erase x,∑ A∈F.filter (fun A => y∈A),s A
  rw [sum_congr rfl point,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_filter]

theorem score_nonnegative_of_conditioned_balances
    (F : Finset (Finset V)) (T : Finset V) (x : V)
    (sub : ∀ A∈F,A⊆T)
    (base : 0≤ordinaryBalance F x)
    (conditional : ∀ y∈T.erase x,0≤ordinaryBalance (F.filter (fun A => y∈A)) x) :
    0≤score F x := by
  rw [score_eq_sum_conditioned_balances F T x sub]
  exact add_nonneg base (sum_nonneg conditional)

#print axioms score_eq_sum_conditioned_balances
#print axioms score_nonnegative_of_conditioned_balances
end UnionClosedBoundary
