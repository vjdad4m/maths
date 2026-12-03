import MatchingJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MatchingJoin
open Finset SimpleGraph
open scoped BigOperators
open private sum_excluding adjacent from MatchingJoin
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000

/-- Summing 1/(degree sum) over ordered adjacent pairs counts
each undirected edge twice and is the GraphCalc harmonic index. -/
def harmonic (k m : ℕ) : ℚ :=
  ∑ x : V k m,∑ y : V k m, if (graph k m).Adj x y
    then 1/(((graph k m).degree x : ℚ)+(graph k m).degree y) else 0

private def weight (k m : ℕ) (x y : V k m) : ℚ :=
  if (graph k m).Adj x y then 1/(((graph k m).degree x : ℚ)+(graph k m).degree y) else 0
private def D (k m : ℕ) : ℚ := (k-1+2*m : ℕ)
private def d (k : ℕ) : ℚ := (k+1 : ℕ)

private theorem row_core (k m : ℕ) (a : Fin k) :
    (∑ y : V k m,weight k m (.inl a) y) =
      (k-1 : ℕ)*(1/(D k m+D k m))+(2*m : ℚ)*(1/(D k m+d k)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  unfold weight
  simp only [degree_left,degree_right]
  change (∑ b : Fin k,if a≠b then 1/(D k m+D k m) else (0:ℚ))+
    (∑ _i : Fin m,∑ _b : Bool,1/(D k m+d k))=_
  rw [sum_excluding]
  simp [nsmul_eq_mul,mul_comm,mul_assoc]

private theorem row_leaf (k m : ℕ) (i : Fin m) (a : Bool) :
    (∑ y : V k m,weight k m (.inr (i,a)) y) =
      (k:ℚ)*(1/(D k m+d k))+1/(d k+d k) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  unfold weight
  simp only [degree_left,degree_right]
  change (∑ _b : Fin k,1/(d k+D k m))+(∑ j : Fin m,∑ b : Bool,
    if i=j ∧ a≠b then 1/(d k+d k) else (0:ℚ))=_
  have q (j : Fin m) :
      (∑ b : Bool,if i=j ∧ a≠b then 1/(d k+d k) else (0:ℚ)) =
      if i=j then 1/(d k+d k) else (0:ℚ) := by
    by_cases e : i=j
    · subst j
      simp only [true_and,if_pos]
      rw [sum_excluding]
      simp
    · simp [e]
  simp_rw [q]
  simp [add_comm,nsmul_eq_mul]

theorem harmonic_formula (k m : ℕ) (hm : 0<m) :
    harmonic k m=(k:ℚ)*(k-1 : ℕ)/(2*D k m)+(4*k*m : ℚ)/(D k m+d k)+m/d k := by
  change (∑ x : V k m,∑ y : V k m,weight k m x y)=_
  rw [Fintype.sum_sum_type]
  simp_rw [row_core]
  have h (q : Fin m×Bool) :
      (∑ y : V k m,weight k m (.inr q) y) =
        (k:ℚ)*(1/(D k m+d k))+1/(d k+d k) := row_leaf k m q.1 q.2
  simp_rw [h]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  push_cast
  have Dpos : 0<D k m := by unfold D; exact_mod_cast (show 0<k-1+2*m by omega)
  have dpos : 0<d k := by unfold d; positivity
  have sumpos : 0<D k m+d k := add_pos Dpos dpos
  field_simp [Dpos.ne',dpos.ne',sumpos.ne']
  ring

theorem harmonic_cap (k m : ℕ) (hm : 0<m) :
    harmonic k m≤5*(k:ℚ)/2+m/(k+1 : ℚ) := by
  have Dpos : 0<D k m := by unfold D; exact_mod_cast (show 0<k-1+2*m by omega)
  have DK : (k-1:ℕ)≤D k m := by unfold D; exact_mod_cast (show k-1≤k-1+2*m by omega)
  have dv : d k=(k:ℚ)+1 := by simp [d]
  have cross : (2*m : ℚ)≤D k m+d k := by
    have e : (2*m : ℕ)≤k-1+2*m := by omega
    have h : (2*m : ℚ)≤D k m := by unfold D; exact_mod_cast e
    rw [dv]
    linarith [show (0:ℚ)≤k by exact_mod_cast Nat.zero_le k]
  have coreH : (k:ℚ)*(k-1 : ℕ)/(2*D k m)≤(k:ℚ)/2 := by
    apply (div_le_iff₀ (by positivity : 0<2*D k m)).mpr
    have h := mul_le_mul_of_nonneg_left DK (show (0:ℚ)≤k by positivity)
    linarith
  have crossH : (4*k*m : ℚ)/(D k m+d k)≤2*k := by
    apply (div_le_iff₀ (by rw [dv]; positivity : 0<D k m+d k)).mpr
    have l := mul_le_mul_of_nonneg_left cross (show (0:ℚ)≤2*k by positivity)
    linarith
  rw [harmonic_formula k m hm,←dv]
  linarith

theorem normalized1778_counterexample :
    (graph 2 12).Connected ∧ cover 2 12=14 ∧ harmonic 2 12=1307/175 ∧
      ¬(cover 2 12 : ℚ)≤2*harmonic 2 12-1 := by
  have c := cover_exact 2 12 (by decide)
  have h : harmonic 2 12=1307/175 := by rw [harmonic_formula _ _ (by decide)]; norm_num [D,d]
  refine ⟨connected 2 12 (by decide),c,h,?_⟩
  rw [c,h]
  norm_num

theorem cover_not_affine_in_harmonic (A K : ℕ) :
    ∃ k m,0<k ∧ 0<m ∧ (A:ℚ)*harmonic k m+K<(cover k m : ℚ) := by
  let k := 2*A+2
  let m := 5*A*k+2*K+1
  have hk : 0<k := by dsimp [k]; omega
  have hm : 0<m := by dsimp [m]; omega
  have h := harmonic_cap k m hm
  have ka : (A:ℚ)≤((k:ℚ)+1)/2 := by dsimp [k]; push_cast; linarith
  have kp : 0<(k:ℚ)+1 := by positivity
  have p : ((k:ℚ)+1)/2*((m:ℚ)/(k+1))=m/2 := by field_simp
  have q := mul_le_mul_of_nonneg_right ka (div_nonneg (Nat.cast_nonneg m) kp.le)
  rw [p] at q
  have r := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤A by positivity)
  have e : (m:ℚ)=5*A*k+2*K+1 := by dsimp [m]; push_cast; ring
  refine ⟨k,m,hk,hm,?_⟩
  rw [cover_exact k m hm]
  push_cast
  have nn : (0:ℚ)≤k := Nat.cast_nonneg k
  nlinarith

theorem normalized1811_counterexample :
    (graph 2 14).Connected ∧ cover 2 14=16 ∧ harmonic 2 14=1427/174 ∧
      ¬(cover 2 14 : ℚ)≤(35/18)*harmonic 2 14 := by
  have c := cover_exact 2 14 (by decide)
  have h : harmonic 2 14=1427/174 := by rw [harmonic_formula _ _ (by decide)]; norm_num [D,d]
  refine ⟨connected 2 14 (by decide),c,h,?_⟩
  rw [c,h]
  norm_num

#print axioms normalized1811_counterexample
#print axioms harmonic_formula
#print axioms normalized1778_counterexample
#print axioms cover_not_affine_in_harmonic
end MatchingJoin
