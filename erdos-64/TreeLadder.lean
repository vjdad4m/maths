import TreeSpectral
import WalkEnergy

/-!
# A finite symmetric matrix for the nonbacktracking moments
A chain of L+2 copies suffices to realize all moments through degree L.
-/
namespace Erdos64.Tree
open Finset Matrix Walks
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Model (P : Kernel I) where
  J : Kernel I
  B : Kernel I
  C : Kernel I
  D : Kernel I
  symJ : Jᵀ = J
  symC : Cᵀ = C
  symD : Dᵀ = D
  jj : J * J = 1
  jb : J * B = P
  cc : C * C = (2/3:ℝ) • B + (1/3:ℝ) • (1 : Kernel I)
  dd : D * D = (1/3:ℝ) • (1 - C*C)

def alpha : ℝ := Real.sqrt 2 / 2

theorem alpha_sq : 2*alpha^2 = 1 := by
  unfold alpha
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

namespace Model
variable {P : Kernel I} (M : Model P)

def head := M.C * M.J * M.C

def link (i : ℕ) := if i=0 then M.D else (2/3*alpha : ℝ) • (1 : Kernel I)

theorem head_sym : M.headᵀ = M.head := by
  rw [head,transpose_mul,transpose_mul,M.symJ,M.symC,Matrix.mul_assoc]

theorem link_sym (i : ℕ) : (M.link i)ᵀ = M.link i := by
  unfold link
  split
  · exact M.symD
  · rw [transpose_smul,transpose_one]

def T (L : ℕ) : Kernel (Fin (L+2) × I) := Matrix.of fun u v =>
  (if u.1.val = 0 ∧ v.1.val = 0 then M.head u.2 v.2 else 0) +
  (if v.1.val = u.1.val+1 then M.link u.1.val u.2 v.2 else 0) +
  (if u.1.val = v.1.val+1 then M.link v.1.val u.2 v.2 else 0)

theorem T_sym (L : ℕ) : (M.T L)ᵀ = M.T L := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have hh : M.head b a = M.head a b := congrArg (fun X => X a b) M.head_sym
  have hl (k : ℕ) : M.link k b a = M.link k a b :=
    congrArg (fun X => X a b) (M.link_sym k)
  simp only [T,transpose_apply,of_apply,hh,hl,and_comm]
  ring

variable (v : I → ℝ)

def layer : ℕ → ℕ → I → ℝ
  | n, 0 => M.C *ᵥ (P^n) *ᵥ v
  | 0, _+1 => 0
  | n+1, 1 => (3/2:ℝ) • (M.D *ᵥ M.C *ᵥ (P^n) *ᵥ v)
  | n+1, j+2 => alpha • layer n (j+1)

theorem vanishes (n j : ℕ) (hj : n < j) : M.layer v n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rw [layer]
  | succ n ih =>
    match j with
    | 0 => omega
    | 1 => omega
    | j+2 => rw [layer,ih _ (by omega),smul_zero]

def vec (L n : ℕ) : Fin (L+2) × I → ℝ := fun u => M.layer v n u.1.val u.2

theorem up (n L k : ℕ) (hn : n < L+2) (B : Kernel I) (a : I) :
    (∑ j : Fin (L+2), if j.val = k then (B *ᵥ M.layer v n j.val) a else 0) =
      (B *ᵥ M.layer v n k) a := by
  by_cases hk : k < L+2
  · let i : Fin (L+2) := ⟨k,hk⟩
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [i]
    intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h))
  · have hh (j : Fin (L+2)) : j.val ≠ k := by omega
    simp [hh,M.vanishes v n k (by omega)]

theorem act (L n : ℕ) (hn : n < L+2) (i : Fin (L+2)) (a : I) :
    (M.T L *ᵥ M.vec v L n) (i,a) =
      (if i.val = 0 then (M.head *ᵥ M.layer v n 0) a else 0) +
      (M.link i.val *ᵥ M.layer v n (i.val+1)) a +
      (if i.val = 0 then 0 else
        (M.link (i.val-1) *ᵥ M.layer v n (i.val-1)) a) := by
  have down (j : Fin (L+2)) (b : I) :
      (if i.val = j.val+1 then M.link j.val a b else 0) =
      (if i.val = 0 then 0 else
        if j.val = i.val-1 then M.link (i.val-1) a b else 0) := by
    by_cases h : i.val = j.val+1
    · simp [h]
    by_cases h0 : i.val = 0
    · simp [h,h0]
    simp [h,h0,show j.val ≠ i.val-1 by omega]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,T,of_apply,vec,down,add_mul,ite_mul,
    zero_mul,sum_add_distrib,← ite_and]
  by_cases he : i.val = 0
  · simp only [he,true_and,if_true,and_self,zero_mul,Finset.sum_const_zero]
    simp only [← Finset.ite_sum_zero]
    exact congrArg (· + (0:ℝ)) (congrArg₂ (· + ·)
      (M.up v n L 0 hn M.head a) (M.up v n L (0+1) hn (M.link 0) a))
  · simp only [he,false_and,if_false,Finset.sum_const_zero,← Finset.ite_sum_zero,zero_add]
    exact congrArg₂ (· + ·) (M.up v n L (i.val+1) hn (M.link i.val) a)
      (M.up v n L (i.val-1) hn (M.link (i.val-1)) a)


theorem row_zero (n : ℕ) (a : I) :
    M.layer v (n+2) 0 a =
      3/2 * ((M.head *ᵥ M.layer v (n+1) 0) a +
        (M.D *ᵥ M.layer v (n+1) 1) a) - 1/2 * M.layer v n 0 a := by
  let y := (P^n) *ᵥ v
  have jp : M.J * P = M.B := by
    calc
      _ = M.J * (M.J * M.B) := congrArg (fun A => M.J * A) M.jb.symm
      _ = _ := by rw [← Matrix.mul_assoc,M.jj,Matrix.one_mul]
  have cc (w : I → ℝ) : M.C *ᵥ M.C *ᵥ w =
      (2/3:ℝ) • (M.B *ᵥ w) + (1/3:ℝ) • w := by
    rw [mulVec_mulVec,M.cc,add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec]
  have hh : M.head *ᵥ M.C *ᵥ P *ᵥ y =
      (2/3:ℝ) • (M.C *ᵥ P *ᵥ P *ᵥ y) + (1/3:ℝ) • (M.C *ᵥ M.B *ᵥ y) := by
    rw [head,← mulVec_mulVec,← mulVec_mulVec,cc]
    simp only [mulVec_add,mulVec_smul]
    rw [mulVec_mulVec (P *ᵥ y) M.J M.B,M.jb,mulVec_mulVec y M.J P,jp]
  have hd : M.D *ᵥ ((3/2:ℝ) • (M.D *ᵥ M.C *ᵥ y)) =
      (3/2:ℝ) • ((1/3:ℝ) • (M.C *ᵥ y - M.C *ᵥ
        ((2/3:ℝ) • (M.B *ᵥ y) + (1/3:ℝ) • y))) := by
    rw [mulVec_smul,mulVec_mulVec (M.C *ᵥ y) M.D M.D,M.dd,smul_mulVec_assoc,sub_mulVec,
      one_mulVec,← mulVec_mulVec (M.C *ᵥ y) M.C M.C,cc y]
  rw [layer,layer,layer,layer,pow_succ' P (n+1),pow_succ' P n,
    ← mulVec_mulVec v P,← mulVec_mulVec v P]
  change (M.C *ᵥ P *ᵥ P *ᵥ y) a =
    3/2 * ((M.head *ᵥ M.C *ᵥ P *ᵥ y) a +
      (M.D *ᵥ ((3/2:ℝ) • (M.D *ᵥ M.C *ᵥ y))) a) - 1/2*(M.C *ᵥ y) a
  rw [hh,hd]
  simp only [mulVec_add,mulVec_smul,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem recurrence (L n : ℕ) (hn : n+2 ≤ L) :
    M.vec v L (n+2) = (3/2:ℝ) • (M.T L *ᵥ M.vec v L (n+1)) - (1/2:ℝ) • M.vec v L n := by
  funext ⟨i,a⟩
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [M.act _ _ _ (by omega)]
  unfold vec
  match hi : i.val with
  | 0 =>
    simp only [if_true,link,add_zero]
    exact M.row_zero v n a
  | 1 =>
    simp only [Nat.one_ne_zero,if_false,one_add_one_eq_two,zero_add,Nat.sub_self,link,if_true,
      smul_mulVec_assoc,one_mulVec,Pi.smul_apply,smul_eq_mul]
    simp only [layer,Pi.smul_apply,smul_eq_mul]
    have hh : 2*alpha^2*M.layer v n 1 a = 1*M.layer v n 1 a := by rw [alpha_sq]
    linarith
  | j+2 =>
    simp only [Nat.succ_ne_zero,if_false,zero_add,Nat.succ_sub_one,link,smul_mulVec_assoc,
      one_mulVec,Pi.smul_apply,smul_eq_mul]
    rw [layer,layer]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hh : 2*alpha^2*M.layer v n (j+2) a = 1*M.layer v n (j+2) a := by rw [alpha_sq]
    linarith

theorem first (hC : M.C *ᵥ v = v) (hD : M.D *ᵥ v = 0) (hB : M.B *ᵥ v = v)
    (L : ℕ) : M.vec v L 1 = M.T L *ᵥ M.vec v L 0 := by
  funext ⟨i,a⟩
  rw [M.act _ _ _ (by omega)]
  unfold vec
  match hi : i.val with
  | 0 =>
    simp only [if_true,link,add_zero,layer,pow_zero,pow_one,one_mulVec,hC,mulVec_zero,
      Pi.zero_apply,head,← M.jb,← mulVec_mulVec,hB]
  | 1 =>
    simp only [Nat.one_ne_zero,if_false,one_add_one_eq_two,zero_add,Nat.sub_self,link,
      if_true,layer,pow_zero,one_mulVec,hC,hD,mulVec_zero,smul_zero,Pi.zero_apply]
  | j+2 =>
    rw [M.vanishes v 1 (j+2) (by omega)]
    simp only [Nat.succ_ne_zero,if_false,zero_add,Nat.succ_sub_one,layer,mulVec_zero,
      Pi.zero_apply]

theorem corr (hC : M.C *ᵥ v = v) (L n : ℕ) :
    M.vec v L 0 ⬝ᵥ M.vec v L n = v ⬝ᵥ (P^n) *ᵥ v := by
  simp only [dotProduct,Fintype.sum_prod_type,vec]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · change M.layer v 0 0 ⬝ᵥ M.layer v n 0 = v ⬝ᵥ (P^n) *ᵥ v
    rw [layer,layer,pow_zero,one_mulVec,hC,dotProduct_mulVec,← mulVec_transpose,M.symC,hC]
  · intro j _ hj
    have hh : 0 < j.val := by
      by_contra hn
      exact hj (Fin.ext (show j.val = 0 by omega))
    simp [M.vanishes v 0 _ hh]

end Model
end
end Erdos64.Tree
