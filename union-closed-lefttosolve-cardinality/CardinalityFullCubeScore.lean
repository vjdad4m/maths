import CardinalityThreeGateFiberObstructions

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- In a whole powerset, adding the missing point exactly cancels its
weighted contribution, including any fixed exterior size. -/
theorem framed_powerset_sum_zero (T : Finset V) (r : ℕ) :
    (∑ A∈T.powerset,framedGateScore T r A)=0 := by
  classical
  let q (x : V) (A : Finset V) := contribution x A+(r:ℤ)*(if x∈A then 1 else -1)
  have frame (A : Finset V) :
      framedGateScore T r A=∑ x∈T,q x A := by
    rw [framedGateScore,memberBlockScore,←sum_signed_hits,mul_sum,←sum_add_distrib]
  rw [sum_congr rfl (fun A _ => frame A),sum_comm]
  apply sum_eq_zero
  intro x xT
  let S := T.erase x
  have nt : x∉S := notMem_erase _ _
  have ntA (A : Finset V) (a : A∈S.powerset) : x∉A :=
    fun xa => nt (mem_powerset.mp a xa)
  have sT : insert x S=T := insert_erase xT
  have dis : Disjoint S.powerset (S.powerset.image (insert x)) := by
    apply disjoint_left.mpr
    intro A a y
    obtain ⟨B,_,rfl⟩ := mem_image.mp y
    exact ntA _ a (mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (↑S.powerset : Set (Finset V)) := by
    intro A a B b e
    have h := congrArg (fun D : Finset V => D.erase x) e
    simpa [ntA A a, ntA B b] using h
  have cube : T.powerset=S.powerset∪S.powerset.image (insert x) := by
    rw [←sT,powerset_insert]
  rw [cube,sum_union dis,sum_image inj,←sum_add_distrib]
  apply sum_eq_zero
  intro A a
  have n := ntA A a
  simp only [q,contribution,if_neg n,if_pos (mem_insert_self x A),card_insert_of_notMem n,
    Nat.cast_add,Nat.cast_one]
  ring

/-- Coefficients of a trace with a specified rank; the reference
frame includes an arbitrary fixed exterior size. -/
def framedRankScore (n r a : ℕ) : ℤ :=
  (2*(a:ℤ)-(n:ℤ))*((r:ℤ)+(a:ℤ))-((n:ℤ)-(a:ℤ))

theorem framedGateScore_eq_rank (T A : Finset V) (r : ℕ) (sub : A⊆T) :
    framedGateScore T r A=framedRankScore T.card r A.card := by
  simp only [framedGateScore,framedRankScore,memberBlockScore_formula,gateImbalance,
    inter_eq_left.mpr sub]
  ring

theorem framedRankScore_nonpos (n r a : ℕ) (h : 2*a≤n) :
    framedRankScore n r a≤0 := by
  have l : (2:ℤ)*(a:ℤ)-(n:ℤ)≤0 := by omega
  have u : (0:ℤ)≤(r:ℤ)+(a:ℤ) := by omega
  have m := mul_nonpos_of_nonpos_of_nonneg l u
  unfold framedRankScore
  omega

theorem framedRankScore_nonneg (n r a : ℕ) (h : n<2*a) :
    0≤framedRankScore n r a := by
  have l : (1:ℤ)≤(2:ℤ)*(a:ℤ)-(n:ℤ) := by omega
  have u : (0:ℤ)≤(r:ℤ)+(a:ℤ) := by omega
  have m := Int.mul_le_mul_of_nonneg_right l u
  unfold framedRankScore
  omega

theorem framedRankScore_neg (n r a : ℕ) (hp : 0<n) (h : 2*a≤n) :
    framedRankScore n r a<0 := by
  have l : (2:ℤ)*(a:ℤ)-(n:ℤ)≤0 := by omega
  have u : (0:ℤ)≤(r:ℤ)+(a:ℤ) := by omega
  have m := mul_nonpos_of_nonpos_of_nonneg l u
  unfold framedRankScore
  omega

theorem framedRankScore_pos (n r a : ℕ) (h : n<2*a) :
    0<framedRankScore n r a := by
  have l : (1:ℤ)≤(2:ℤ)*(a:ℤ)-(n:ℤ) := by omega
  have u : (0:ℤ)≤(r:ℤ)+(a:ℤ) := by omega
  have m := Int.mul_le_mul_of_nonneg_right l u
  unfold framedRankScore
  omega

#print axioms framed_powerset_sum_zero
#print axioms framedRankScore_nonneg
end UnionClosedBoundary
