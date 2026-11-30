import CardinalityFiniteMask
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

namespace UnionClosedBoundary.FiniteMask
open Finset

def triInside (S : List ℕ) (x : ℕ) : Prop :=
  ((decode 11 x).card=3∨(decode 11 x).card=4) ∧ ∃ b∈S, x&&&b=x

instance (S : List ℕ) (x : ℕ) : Decidable (triInside S x) := by
  unfold triInside
  infer_instance

def triCredit (S : List ℕ) (x : ℕ) : ℤ :=
  if triInside S x then (if (decode 11 x).card=3 then 23 else 19)
  else if (decode 11 x).card=6 then -1
  else if (decode 11 x).card=7 then -9
  else if (decode 11 x).card=8 then -23
  else if (decode 11 x).card=9 then -61
  else 0

structure TriRow where
  a : ℕ
  b : ℕ
  up : Bool
  weight : ℕ
  deriving DecidableEq

def TriRow.join (r : TriRow) := r.a ||| r.b

def TriRow.valid (r : TriRow) (S xs : List ℕ) : Prop :=
  r.a∈xs ∧ r.b∈xs ∧
    if r.up then r.join∈xs else (decode 11 r.join).card=5 ∧ r.join∉S

instance (r : TriRow) (S xs : List ℕ) : Decidable (r.valid S xs) := by
  unfold TriRow.valid
  infer_instance

def TriRow.coeff (r : TriRow) (x : ℕ) : ℤ :=
  (if x=r.a then 1 else 0)+(if x=r.b then 1 else 0)-
    (if r.up && x==r.join then 1 else 0)

def triResidual (S : List ℕ) (W : List TriRow) (k x : ℕ) : ℤ :=
  k*triCredit S x-∑ r∈W.toFinset, (r.weight:ℤ)*r.coeff x

def triCost (S xs : List ℕ) (W : List TriRow) (k : ℕ) : ℤ :=
  (∑ r∈W.toFinset, (r.weight:ℤ))+
    ∑ x∈xs.toFinset, if x∈S then triResidual S W k x else max 0 (triResidual S W k x)

def triCreditCheck (S xs : List ℕ) (W : List TriRow) (k : ℕ) : Prop :=
  0<k ∧ (∀ x∈xs,x<2048) ∧
  (∀ x∈List.range 2048, triInside S x → x∈xs) ∧
  (∀ r∈W, r.valid S xs) ∧ triCost S xs W k≤445*k

instance (S xs : List ℕ) (W : List TriRow) (k : ℕ) : Decidable (triCreditCheck S xs W k) := by
  unfold triCreditCheck
  infer_instance

theorem triCreditCheck_sound
    (S xs : List ℕ) (W : List TriRow) (k : ℕ) (ok : triCreditCheck S xs W k)
    (v : ℕ → ℤ) (binary : ∀ a, v a=0∨v a=1) (known : ∀ a∈S, v a=1)
    (forbid : ∀ a, (decode 11 a).card=5 → a∉S → v a=0)
    (closed : ∀ a b, v a+v b-v (a|||b)≤1) :
    (∑ x∈xs.toFinset, triCredit S x*v x)≤445 := by
  classical
  obtain ⟨hk,_,_,checked,cost⟩ := ok
  let I := xs.toFinset
  let R := W.toFinset
  let expr (r : TriRow) := v r.a+v r.b-(if r.up then v r.join else 0)
  have row_le (r : TriRow) (hr : r∈R) : expr r≤1 := by
    obtain ⟨_,_,ok⟩ := checked r (List.mem_toFinset.mp hr)
    by_cases up : r.up=true
    · simpa [expr,TriRow.join,up] using closed r.a r.b
    · simp only [up] at ok
      have zero := forbid r.join ok.1 ok.2
      have le := closed r.a r.b
      change v r.a+v r.b-v r.join≤1 at le
      simpa [expr,up,zero] using le
  have row_sum (r : TriRow) (hr : r∈R) :
      (∑ x∈I, r.coeff x*v x)=expr r := by
    obtain ⟨a,b,chk⟩ := checked r (List.mem_toFinset.mp hr)
    have ha : r.a∈I := List.mem_toFinset.mpr a
    have hb : r.b∈I := List.mem_toFinset.mpr b
    by_cases up : r.up=true
    · have hJ : r.join∈I := List.mem_toFinset.mpr (by simpa [up] using chk)
      simp only [TriRow.coeff,up,Bool.true_and,beq_iff_eq,expr,if_true,
        sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,ite_mul,one_mul,zero_mul,
        sum_ite_eq',ha,hb,hJ]
    · simp only [TriRow.coeff,expr,up,Bool.false_and,
        Bool.false_eq_true,if_false,sub_zero,add_mul,sum_add_distrib,ite_mul,
        one_mul,zero_mul,sum_ite_eq',ha,hb,if_true]
  have rem (x : ℕ) :
      triResidual S W k x*v x≤if x∈S then triResidual S W k x else max 0 (triResidual S W k x) := by
    by_cases yes : x∈S
    · simp [yes,known x yes]
    · rw [if_neg yes]
      rcases binary x with h|h
      · rw [h,mul_zero]
        exact le_max_left _ _
      · rw [h,mul_one]
        exact le_max_right _ _
  have e : (k:ℤ)*(∑ x∈I, triCredit S x*v x) =
      (∑ r∈R, (r.weight:ℤ)*expr r)+(∑ x∈I, triResidual S W k x*v x) := by
    rw [mul_sum]
    calc
      _ = ∑ x∈I, ((∑ r∈R, (r.weight:ℤ)*r.coeff x)+triResidual S W k x)*v x := by
        apply sum_congr rfl
        intro x _
        unfold triResidual
        change _ = ((∑ r∈R, (r.weight:ℤ)*r.coeff x)+
          ((k:ℤ)*triCredit S x-∑ r∈R, (r.weight:ℤ)*r.coeff x))*v x
        ring
      _ = (∑ x∈I, (∑ r∈R, (r.weight:ℤ)*r.coeff x)*v x)+
          (∑ x∈I, triResidual S W k x*v x) := by simp_rw [add_mul,sum_add_distrib]
      _ = _ := by
        congr 1
        simp_rw [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro r rr
        simp_rw [mul_assoc]
        rw [←mul_sum,row_sum r rr]
  have h1 : (∑ r∈R, (r.weight:ℤ)*expr r)≤∑ r∈R, (r.weight:ℤ) := by
    apply sum_le_sum
    intro r hr
    simpa using mul_le_mul_of_nonneg_left (row_le r hr) (Int.natCast_nonneg r.weight)
  have h2 := sum_le_sum (s:=I) (fun x _ => rem x)
  have fin : (k:ℤ)*(∑ x∈I, triCredit S x*v x)≤(k:ℤ)*445 := by
    rw [e]
    have z := add_le_add h1 h2
    change triCost S xs W k≤(445:ℤ)*k at cost
    exact z.trans (cost.trans_eq (mul_comm _ _))
  exact le_of_mul_le_mul_left fin (by exact_mod_cast hk)

#print axioms triCreditCheck_sound
end UnionClosedBoundary.FiniteMask
