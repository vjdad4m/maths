import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset
namespace LapComplement

/-- Centered color indicator, scaled by the number of colors. -/
def colorMode {k : ℕ} (a i : Fin k) : ℝ := (k:ℝ)*(if i=a then 1 else 0)-1

theorem colorMode_prod_sum {k : ℕ} (a b : Fin k) :
    (∑ i : Fin k,colorMode a i*colorMode b i) =
      if a=b then (k:ℝ)*((k:ℝ)-1) else -(k:ℝ) := by
  let p (i : Fin k) : ℝ := if i=a then 1 else 0
  let q (i : Fin k) : ℝ := if i=b then 1 else 0
  have pp : (∑ i,p i)=1 := by simp [p]
  have qq : (∑ i,q i)=1 := by simp [q]
  have pq : (∑ i,p i*q i)=if a=b then 1 else 0 := by
    by_cases h : a=b
    · subst b
      have e (i : Fin k) : p i*q i=p i := by
        dsimp only [p,q]
        split <;> simp
      simp [e,pp]
    · have e (i : Fin k) : p i*q i=0 := by
        by_cases hi : i=a
        · simp [p,q,hi,h]
        · simp [p,hi]
      simp [e,h]
  have expand (i : Fin k) : colorMode a i*colorMode b i =
      (k:ℝ)^2*(p i*q i)-(k:ℝ)*p i-(k:ℝ)*q i+1 := by
    change ((k:ℝ)*p i-1)*((k:ℝ)*q i-1)=_
    ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,pp,qq,pq,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  split <;> ring

#print axioms colorMode_prod_sum
end LapComplement
