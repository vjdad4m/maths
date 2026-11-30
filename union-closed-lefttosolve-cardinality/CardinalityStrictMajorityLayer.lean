import CardinalityDisjointFamilyProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private def incidence (M : Finset (Finset V)) (x : V) : ℤ :=
  ∑ A∈M,if x∈A then 1 else 0

private theorem sum_incidence (M : Finset (Finset V)) (U : Finset V)
    (sub : ∀ A∈M,A⊆U) :
    (∑ x∈U,incidence M x)=∑ A∈M,(A.card:ℤ) := by
  classical
  unfold incidence
  rw [sum_comm]
  apply sum_congr rfl
  intro A ma
  have e : U.filter (fun x => x∈A)=A := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub A ma h,h⟩⟩
  rw [sum_boole,e]

private theorem weighted_linear_lower (M : Finset (Finset V)) (x : V) (k : ℕ)
    (sizes : ∀ A∈M,k≤A.card) :
    (2*(k:ℤ)+1)*incidence M x-((∑ A∈M,(A.card:ℤ))+(M.card:ℤ))≤score M x := by
  classical
  have ones : (∑ _∈M,(1:ℤ))=(M.card:ℤ) := by simp
  unfold score incidence
  rw [mul_sum,←ones,←sum_add_distrib,←sum_sub_distrib]
  apply sum_le_sum
  intro A a
  by_cases h : x∈A
  · have mn := sizes A a
    simp [h,contribution]
    omega
  · simp [h,contribution]; omega

private theorem ordinary_linear (M : Finset (Finset V)) (x : V) :
    (∑ A∈M,if x∈A then (1:ℤ) else -1)=2*incidence M x-(M.card:ℤ) := by
  classical
  have ones : (∑ _∈M,(1:ℤ))=(M.card:ℤ) := by simp
  unfold incidence
  rw [mul_sum,←ones,←sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  by_cases h : x∈A <;> simp [h]

/-- If the family has a nonempty member and all its nonempty members
are strict majorities of the ground set, a point simultaneously has
nonnegative ordinary and cardinality-weighted balance. This does not
require union closure or a bound on the size of the ground set. -/
theorem strict_majority_family_has_double_witness
    (F : Finset (Finset V)) (U : Finset V) (k : ℕ)
    (half : U.card+1≤2*k)
    (sub : ∀ A∈F,A⊆U)
    (sizes : ∀ A∈F,A.Nonempty → k≤A.card)
    (someMember : ∃ A∈F,A.Nonempty) :
    ∃ x∈U, 0≤score F x ∧ 0≤∑ A∈F,if x∈A then (1:ℤ) else -1 := by
  classical
  let M := F.erase ∅
  let n : ℤ := U.card
  let m : ℤ := M.card
  let T : ℤ := ∑ A∈M,(A.card:ℤ)
  have props (A : Finset V) (a : A∈M) : A∈F ∧ A.Nonempty := by
    obtain ⟨h,mem⟩ := mem_erase.mp a
    exact ⟨mem,nonempty_iff_ne_empty.mpr h⟩
  obtain ⟨B,bF,bN⟩ := someMember
  have bM : B∈M := mem_erase.mpr ⟨nonempty_iff_ne_empty.mp bN,bF⟩
  have up : U.Nonempty := bN.mono (sub B bF)
  have npos : 0<n := by dsimp [n]; exact_mod_cast card_pos.mpr up
  have mpos : 0<m := by dsimp [m]; exact_mod_cast card_pos.mpr (show M.Nonempty from ⟨B,bM⟩)
  obtain ⟨x,xU,max⟩ := exists_max_image U (incidence M) up
  let a : ℤ := incidence M x
  have tn : T≤n*a := by
    have h : (∑ y∈U,incidence M y)≤∑ _∈U,a := sum_le_sum (fun y hy => max y hy)
    rw [sum_incidence M U (fun A a => sub A (props A a).1),sum_const,nsmul_eq_mul] at h
    exact h
  have halfZ : n+1≤2*(k:ℤ) := by dsimp [n]; exact_mod_cast half
  have mulpos : 0≤2*(k:ℤ)+1 := by omega
  have allSize (A : Finset V) (h : A∈M) : (k:ℤ)≤(A.card:ℤ) := by
    exact_mod_cast sizes A (props A h).1 (props A h).2
  have rankWeighted (A : Finset V) (h : A∈M) :
      n*((A.card:ℤ)+1)+1≤(2*(k:ℤ)+1)*(A.card:ℤ) := by
    have H := allSize A h
    have z := Int.mul_nonneg (show 0≤2*(k:ℤ)-n-1 by omega)
      (show 0≤(A.card:ℤ)+1 by omega)
    have e : (2*(k:ℤ)+1)*(A.card:ℤ) - (n*((A.card:ℤ)+1)+1) =
      (2*(k:ℤ)-n-1)*((A.card:ℤ)+1)+2*((A.card:ℤ)-(k:ℤ)) := by ring
    omega
  have rankOrdinary (A : Finset V) (h : A∈M) : n+1≤2*(A.card:ℤ) := by
    have z := allSize A h
    omega
  have weightedTotal : n*(T+m)+m≤(2*(k:ℤ)+1)*T := by
    have h := sum_le_sum rankWeighted
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
    change n*(T+m*1)+m*1≤(2*(k:ℤ)+1)*T at h
    simpa using h
  have ordinaryTotal : n*m+m≤2*T := by
    have h := sum_le_sum rankOrdinary
    rw [sum_const,nsmul_eq_mul,←mul_sum] at h
    change m*(n+1)≤2*T at h
    calc
      _ = m*(n+1) := by ring
      _ ≤ _ := h
  have one_weighted : 1≤(2*(k:ℤ)+1)*a-(T+m) := by
    have h := weightedTotal.trans (Int.mul_le_mul_of_nonneg_left tn mulpos)
    have e : (2*(k:ℤ)+1)*(n*a)-n*(T+m)=n*((2*(k:ℤ)+1)*a-(T+m)) := by ring
    have g : m≤n*((2*(k:ℤ)+1)*a-(T+m)) := by rw [←e]; omega
    by_contra! z
    have q := Int.mul_nonpos_of_nonneg_of_nonpos npos.le (show (2*(k:ℤ)+1)*a-(T+m)≤0 by omega)
    omega
  have one_ordinary : 1≤2*a-m := by
    have h := ordinaryTotal.trans (Int.mul_le_mul_of_nonneg_left tn (by decide : (0:ℤ)≤2))
    have e : 2*(n*a)-n*m=n*(2*a-m) := by ring
    have g : m≤n*(2*a-m) := by rw [←e]; omega
    by_contra! z
    have q := Int.mul_nonpos_of_nonneg_of_nonpos npos.le (show 2*a-m≤0 by omega)
    omega
  have scoreM : 1≤score M x := one_weighted.trans (weighted_linear_lower M x k
    (fun A e => sizes A (props A e).1 (props A e).2))
  have ordinaryM : (1:ℤ)≤∑ A∈M,if x∈A then 1 else -1 := by
    rw [ordinary_linear]
    exact one_ordinary
  refine ⟨x,xU,?_,?_⟩
  · by_cases e : (∅:Finset V)∈F
    · unfold score
      rw [←sum_erase_add F _ e]
      change 0≤score M x+contribution x ∅
      have atEmpty : contribution x (∅:Finset V) = -1 := by simp [contribution]
      rw [atEmpty]
      omega
    · have same : M=F := erase_eq_of_notMem e
      rw [same] at scoreM
      omega
  · by_cases e : (∅:Finset V)∈F
    · rw [←sum_erase_add F _ e]
      simp only [notMem_empty,if_false]
      change (0:ℤ)≤(∑ A∈M,if x∈A then 1 else -1)+(-1)
      omega
    · have same : M=F := erase_eq_of_notMem e
      rw [same] at ordinaryM
      omega

#print axioms strict_majority_family_has_double_witness
end UnionClosedBoundary
