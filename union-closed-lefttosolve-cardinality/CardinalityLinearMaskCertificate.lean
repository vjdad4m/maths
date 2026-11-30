import CardinalityClosedMaskTransport
import Mathlib.Algebra.Order.Ring.Int

namespace UnionClosedBoundary
open Finset

inductive LocalMaskRow where
  | lower (a : ℕ)
  | upper (a : ℕ)
  | stable (a b : ℕ)
  | join (a b : ℕ)
  | present (a : ℕ)
  | absent (a : ℕ)
deriving DecidableEq

def maskIndicator (S : Finset ℕ) (a : ℕ) : ℤ := if a∈S then 1 else 0

def maskDelta (a x : ℕ) : ℤ := if x=a then 1 else 0

def maskRowOffset : LocalMaskRow→ℤ
  | .lower _ | .stable _ _ | .absent _ => 0
  | .upper _ | .join _ _ => 1
  | .present _ => -1

def maskRowCoeff : LocalMaskRow→ℕ→ℤ
  | .lower a, x | .present a, x => maskDelta a x
  | .upper a, x | .absent a, x => -maskDelta a x
  | .stable a b, x => maskDelta (a|||b) x-maskDelta a x
  | .join a b, x => maskDelta (a|||b) x-maskDelta a x-maskDelta b x

def validMaskRow (W M Yes No : Finset ℕ) : LocalMaskRow→Bool
  | .lower a | .upper a => decide (a∈W)
  | .stable a b => decide (a∈W ∧ b∈M ∧ a|||b∈W)
  | .join a b => decide (a∈W ∧ b∈W ∧ a|||b∈W)
  | .present a => decide (a∈W ∧ a∈Yes)
  | .absent a => decide (a∈W ∧ a∈No)

def maskCertificateOffset (R : Finset (LocalMaskRow×ℕ)) : ℤ :=
  ∑ e∈R,(e.2:ℤ)*maskRowOffset e.1

def maskCertificateCoeff (R : Finset (LocalMaskRow×ℕ)) (a : ℕ) : ℤ :=
  ∑ e∈R,(e.2:ℤ)*maskRowCoeff e.1 a

private theorem sum_mask_delta (W S : Finset ℕ) (a : ℕ) (aw : a∈W) :
    (∑ x∈W,maskDelta a x*maskIndicator S x)=maskIndicator S a := by
  unfold maskDelta
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq',if_pos aw]

private theorem valid_mask_row_nonnegative
    (W S M Yes No : Finset ℕ) (j : ∀ a∈S,∀ b∈S,a|||b∈S)
    (st : ∀ a∈S,∀ b∈M,a|||b∈S)
    (yp : Yes⊆S) (np : Disjoint No S)
    (row : LocalMaskRow) (valid : validMaskRow W M Yes No row = true) :
    0≤maskRowOffset row+∑ x∈W,maskRowCoeff row x*maskIndicator S x := by
  cases row with
  | lower a =>
    have am : a∈W := of_decide_eq_true valid
    simp only [maskRowOffset,maskRowCoeff,sum_mask_delta W S a am,zero_add]
    by_cases t : a∈S <;> simp [maskIndicator,t]
  | upper a =>
    have am : a∈W := of_decide_eq_true valid
    rw [maskRowOffset]
    simp only [maskRowCoeff,neg_mul,sum_neg_distrib,sum_mask_delta W S a am]
    by_cases m : a∈S <;> simp [maskIndicator,m]
  | stable a b =>
    obtain ⟨aw,bm,uw⟩ : a∈W ∧ b∈M ∧ a|||b∈W := of_decide_eq_true valid
    rw [maskRowOffset]
    simp only [maskRowCoeff,sub_mul,sum_sub_distrib,
      sum_mask_delta W S a aw,sum_mask_delta W S (a|||b) uw]
    by_cases ap : a∈S
    · simp [maskIndicator,ap,st a ap b bm]
    · by_cases u : a|||b∈S <;> simp [maskIndicator,ap,u]
  | join a b =>
    obtain ⟨aw,bw,uw⟩ : a∈W ∧ b∈W ∧ a|||b∈W := of_decide_eq_true valid
    rw [maskRowOffset]
    simp only [maskRowCoeff,sub_mul,sum_sub_distrib,
      sum_mask_delta W S a aw,sum_mask_delta W S b bw,sum_mask_delta W S (a|||b) uw]
    by_cases ap : a∈S <;> by_cases bp : b∈S
    · simp [maskIndicator,ap,bp,j a ap b bp]
    · simp [maskIndicator,ap,bp]
      omega
    · simp [maskIndicator,ap,bp]
      omega
    · by_cases u : a|||b∈S <;> simp [maskIndicator,ap,bp,u]
  | present a =>
    obtain ⟨aw,ay⟩ : a∈W ∧ a∈Yes := of_decide_eq_true valid
    simp only [maskRowOffset,maskRowCoeff,sum_mask_delta W S a aw]
    simp [maskIndicator,yp ay]
  | absent a =>
    obtain ⟨aw,an⟩ : a∈W ∧ a∈No := of_decide_eq_true valid
    rw [maskRowOffset]
    simp only [maskRowCoeff,neg_mul,sum_neg_distrib,sum_mask_delta W S a aw]
    simp [maskIndicator,fun q => disjoint_left.mp np an q]

/-- Audit a sparse integer combination of membership constraints.
If it proves a lower bound greater than minus one, the integer
score is nonnegative. The coefficients can come from any solver;
only the exact checked identities and valid inequalities are used. -/
theorem linear_mask_certificate
    (W S M Yes No : Finset ℕ) (w : ℕ→ℤ) (R : Finset (LocalMaskRow×ℕ)) (d : ℕ)
    (sub : S⊆W) (j : ∀ a∈S,∀ b∈S,a|||b∈S)
    (st : ∀ a∈S,∀ b∈M,a|||b∈S)
    (yp : Yes⊆S) (np : Disjoint No S)
    (valid : ∀ e∈R,validMaskRow W M Yes No e.1=true)
    (dpos : 0<d) (off : maskCertificateOffset R<(d:ℤ))
    (matchCoeff : ∀ a∈W,maskCertificateCoeff R a=(d:ℤ)*w a) :
    0≤∑ a∈S,w a := by
  classical
  have yes : 0≤∑ e∈R,(e.2:ℤ)*(maskRowOffset e.1+
      ∑ a∈W,maskRowCoeff e.1 a*maskIndicator S a) :=
    sum_nonneg fun e em => Int.mul_nonneg (Int.natCast_nonneg _)
      (valid_mask_row_nonnegative W S M Yes No j st yp np e.1 (valid e em))
  have e : (∑ e∈R,(e.2:ℤ)*(maskRowOffset e.1+
      ∑ a∈W,maskRowCoeff e.1 a*maskIndicator S a)) =
      maskCertificateOffset R+∑ a∈W,maskCertificateCoeff R a*maskIndicator S a := by
    simp only [mul_add,sum_add_distrib,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp only [maskCertificateOffset,maskCertificateCoeff,sum_mul]
  rw [e] at yes
  have comp : (∑ a∈W,maskCertificateCoeff R a*maskIndicator S a) =
      (d:ℤ)*(∑ a∈S,w a) := by
    calc
      _ = ∑ a∈W,((d:ℤ)*w a)*maskIndicator S a :=
        sum_congr rfl (fun a am => by rw [matchCoeff a am])
      _ = (d:ℤ)*(∑ a∈W,if a∈S then w a else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        by_cases h : a∈S <;> simp [maskIndicator,h]
      _ = _ := by
        rw [←sum_filter,show W.filter (fun a => a∈S)=S from
          Subset.antisymm (fun _ h => (mem_filter.mp h).2) (fun a aS => mem_filter.mpr ⟨sub aS,aS⟩)]
  rw [comp] at yes
  by_contra! bad
  have neg := Int.mul_le_mul_of_nonneg_left (show (∑ a∈S,w a)≤-1 by omega)
    (show (0:ℤ)≤(d:ℤ) by omega)
  rw [mul_neg_one] at neg
  omega

#print axioms linear_mask_certificate
end UnionClosedBoundary
