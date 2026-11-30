import CardinalityCompletionBudget
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- For an even ground set, the full member pays for part of the
half-size layer, and each larger proper member pays at least k+3.
This gives a size-independent sufficient condition and does not assume
union closure. -/
theorem cardinalityWeighted_half_layer_budget
    (F : Finset (Finset V)) (U : Finset V) (k : ℕ)
    (kpos : 0<k) (hu : U.card=2*k) (uF : U∈F)
    (inside : ∀ A∈F,A⊆U)
    (min : ∀ A∈F,A.Nonempty → k≤A.card)
    (budget :
      let R := (F.erase U).erase ∅
      (k:ℤ)*((R.filter (fun A => A.card=k)).card:ℤ) ≤
      (2*(k:ℤ))*(2*(k:ℤ)-1)+((k:ℤ)+3)*((R.filter (fun A => A.card≠k)).card:ℤ)) :
    ∃ x∈U,0≤score F x := by
  classical
  let R := (F.erase U).erase ∅
  let E := R.filter (fun A => A.card=k)
  let P := R.filter (fun A => A.card≠k)
  let n : ℤ := 2*(k:ℤ)
  have nn : 0<n := by dsimp [n]; omega
  have uN : U.Nonempty := card_pos.mp (by rw [hu]; omega)
  have huZ : (U.card:ℤ)=n := by dsimp [n]; exact_mod_cast hu
  change (k:ℤ)*(E.card:ℤ)≤n*(n-1)+((k:ℤ)+3)*(P.card:ℤ) at budget
  have fields (A : Finset V) (h : A∈R) : A∈F ∧ A.Nonempty := by
    obtain ⟨ne,hh⟩ := mem_erase.mp h
    exact ⟨(mem_erase.mp hh).2,nonempty_iff_ne_empty.mpr ne⟩
  have exactOne (A : Finset V) (h : A∈E) : memberBlockScore U A=-(k:ℤ) := by
    obtain ⟨r,rk⟩ := mem_filter.mp h
    rw [memberBlockScore_formula,inter_eq_left.mpr (inside A (fields A r).1),rk,huZ]
    dsimp [n]
    ring
  have upperOne (A : Finset V) (h : A∈P) : (k:ℤ)+3≤memberBlockScore U A := by
    obtain ⟨r,ne⟩ := mem_filter.mp h
    obtain ⟨aF,aN⟩ := fields A r
    have atLeast := min A aF aN
    have hZ : 0≤(A.card:ℤ)-(k:ℤ)-1 := by omega
    have p := Int.mul_nonneg hZ (show 0≤2*(A.card:ℤ)+3 by omega)
    rw [memberBlockScore_formula,inter_eq_left.mpr (inside A aF),huZ]
    have eq :
        (2*(A.card:ℤ)-n)*(A.card:ℤ)-(n-(A.card:ℤ))-((k:ℤ)+3)=
          ((A.card:ℤ)-(k:ℤ)-1)*(2*(A.card:ℤ)+3) := by dsimp [n]; ring
    omega
  have hE : (∑ A∈E,memberBlockScore U A)=-(k:ℤ)*(E.card:ℤ) := by
    rw [sum_congr rfl exactOne,sum_const,nsmul_eq_mul]
    ring
  have hP : ((k:ℤ)+3)*(P.card:ℤ)≤∑ A∈P,memberBlockScore U A := by
    have h := sum_le_sum upperOne
    rw [sum_const,nsmul_eq_mul] at h
    simpa [mul_comm] using h
  have part : (∑ A∈E,memberBlockScore U A)+(∑ A∈P,memberBlockScore U A)=
      ∑ A∈R,memberBlockScore U A := sum_filter_add_sum_filter_not R _ _
  have hR : -(k:ℤ)*(E.card:ℤ)+((k:ℤ)+3)*(P.card:ℤ)≤∑ A∈R,memberBlockScore U A := by
    rw [←part,hE]
    omega
  have top : memberBlockScore U U=n*n := by
    rw [memberBlockScore_formula,inter_self,huZ]
    ring
  have z : memberBlockScore U (∅:Finset V)= -n := by
    rw [memberBlockScore_formula,empty_inter,card_empty,huZ]
    simp
  have full : n*(n-1)+(∑ A∈R,memberBlockScore U A)≤∑ A∈F,memberBlockScore U A := by
    let Q := F.erase U
    have e : (∑ A∈Q,memberBlockScore U A)+memberBlockScore U U=
        ∑ A∈F,memberBlockScore U A := sum_erase_add _ _ uF
    rw [←e,top]
    have ar : n*(n-1)=n*n-n := by ring
    rw [ar]
    by_cases emp : (∅:Finset V)∈Q
    · have split := sum_erase_add Q (memberBlockScore U) emp
      change (∑ A∈R,memberBlockScore U A)+memberBlockScore U ∅=∑ A∈Q,memberBlockScore U A at split
      rw [z] at split
      omega
    · have eq : R=Q := erase_eq_of_notMem emp
      rw [eq]
      omega
  have debt : -(k:ℤ)*(E.card:ℤ) = -((k:ℤ)*(E.card:ℤ)) := by ring
  rw [debt] at hR
  have sumGood : 0≤∑ x∈U,score F x := by
    unfold score
    rw [sum_comm]
    change 0≤∑ A∈F,memberBlockScore U A
    omega
  by_contra! no
  exact (not_lt_of_ge sumGood) (sum_neg (fun x h => no x h) uN)

#print axioms cardinalityWeighted_half_layer_budget
end UnionClosedBoundary
