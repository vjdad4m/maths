import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

theorem large_same_order_factors (k d : ℕ) (hk : 0 < k) (hd : 0 < d)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d < p ^ k) :
    S.card < k := by
  let t := 2 ^ d
  have ht : 1 < t := Nat.one_lt_pow (by omega) (by decide)
  have th : 1 ≤ t := by omega
  have hpos : 0 < t-1 := by omega
  have sub : S ⊆ (t-1).primeFactors := by
    intro p hp
    obtain ⟨hp0, horder, _⟩ := hS p hp
    have clean : (2 : ZMod p) ^ d = 1 := by rw [← horder, pow_orderOf_eq_one]
    have z : ((t-1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub th]
      simp only [t,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,clean,sub_self]
    exact Nat.mem_primeFactors.mpr ⟨hp0,(ZMod.natCast_eq_zero_iff _ _).mp z,by omega⟩
  have dv : (∏ x ∈ S, x) ∣ t-1 :=
    (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have le : (∏ x ∈ S, x) ≤ t-1 := Nat.le_of_dvd hpos dv
  have l : t ^ S.card ≤ ∏ p ∈ S, p ^ k := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    exact fun p hp => (hS p hp).2.2.le
  rw [Finset.prod_pow] at l
  have e : (∏ x ∈ S, x)^k < t^k := Nat.pow_lt_pow_left (by omega) (by omega)
  have z : t ^ S.card < t ^ k := l.trans_lt e
  by_contra! h
  exact z.not_ge (Nat.pow_le_pow_right (by omega) h)

#print axioms large_same_order_factors
