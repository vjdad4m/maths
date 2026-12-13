import WalkScales

/-!
# The vertex transition matrices of a walk without immediate reversals
-/
namespace Erdos64.Tree
open Finset Matrix SimpleGraph Walks
noncomputable section

variable {I J K : Type*}

def NN (A : Matrix I J ℝ) := ∀ i j, 0 ≤ A i j
def Below (A B : Matrix I J ℝ) := ∀ i j, A i j ≤ B i j

variable [Fintype J] {A A' : Matrix I J ℝ} {B B' : Matrix J K ℝ}

theorem NN.comp (a : NN A) (b : NN B) : NN (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (a i k) (b k j)

theorem Below.left (a : NN A) (b : Below B B') : Below (A*B) (A*B') := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (b k j) (a i k)

theorem Below.right (b : NN B) (a : Below A A') : Below (A*B) (A'*B) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (a i k) (b k j)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def start : Matrix V G.Dart ℝ := Matrix.of fun x a =>
  if x = a.fst then (G.degree x : ℝ)⁻¹ else 0
def read : Matrix G.Dart V ℝ := Matrix.of fun a x => if a.fst = x then 1 else 0
def prob (n : ℕ) : Kernel V := start G * transition G^n * read G
def ret (x : V) (n : ℕ) := prob G n x x
def seamRet (x : V) (i j : ℕ) := (prob G i * prob G j) x x

theorem start_nn : NN (start G) := by
  intro i j
  simp only [start,of_apply]
  split <;> positivity

omit [Fintype V] [DecidableRel G.Adj] in
theorem read_nn : NN (read G) := by
  intro i j
  simp only [read,of_apply]
  split <;> positivity

theorem rs : read G * start G = same G := by
  ext i j
  simp [read,start,same,Matrix.mul_apply,ite_mul,eq_comm]
  split
  · rename_i he; rw [show G.degree i.fst = G.degree j.fst from congrArg (fun x => G.degree x) he]
  · rfl

def scopedTrace (x : V) (X : Kernel G.Dart) :=
  ∑ a ∈ univ.filter (fun a : G.Dart => a.fst = x), X a a

theorem scoped_end (x : V) (Y : Matrix G.Dart V ℝ) :
    scopedTrace G x (Y * start G) = (start G * Y) x x := by
  simp only [scopedTrace,sum_filter,Matrix.mul_apply,start,of_apply,ite_mul,zero_mul]
  apply sum_congr rfl
  intro a _
  by_cases he : a.fst = x
  · simp [he,mul_ite,mul_comm,eq_comm]
  · simp [he,Ne.symm he]

theorem scoped_prob (x : V) (n : ℕ) :
    scopedTrace G x (transition G^n * same G) = ret G x n := by
  rw [← rs,← Matrix.mul_assoc,scoped_end,← Matrix.mul_assoc]
  rfl

variable {G}

omit [DecidableEq V] in
theorem inv_bounds (h : 3 ≤ G.minDegree) (x : V) :
    (G.degree x : ℝ)⁻¹ ≤ 1/3 ∧ (G.degree x : ℝ)⁻¹ ≤ weight G x ∧
    weight G x ≤ (3/2)*(G.degree x : ℝ)⁻¹ := by
  have hh := large h x
  have hd : (3:ℝ) ≤ G.degree x := by exact_mod_cast hh
  have he : (0:ℝ) < G.degree x := by linarith
  have hf : (0:ℝ) < ((G.degree x-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < G.degree x-1 by omega)
  have hg : ((G.degree x-1 : ℕ) : ℝ) + 1 = G.degree x := by
    exact_mod_cast (show G.degree x-1 + 1 = G.degree x by omega)
  unfold weight
  rw [inv_le_iff_one_le_mul₀ he,inv_le_inv₀ he hf,← div_eq_mul_inv,le_div_iff₀ he,
    inv_mul_le_iff₀ hf]
  constructor
  · linarith
  constructor <;> linarith

theorem sr (h : 3 ≤ G.minDegree) : start G * read G = 1 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases he : x = y
  · subst y
    have hh := large h x
    have hd : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (show G.degree x ≠ 0 by omega)
    rw [if_pos rfl]
    have eq (a : G.Dart) : start G x a * read G a x =
        if a.fst = x then (G.degree x : ℝ)⁻¹ else 0 := by
      by_cases ha : a.fst = x
      · simp [ha,start,read]
      · simp [ha,start,read,Ne.symm ha]
    simp_rw [eq]
    rw [← sum_filter,sum_const,nsmul_eq_mul,dart_fst_fiber_card_eq_degree,mul_inv_cancel₀ hd]
  · rw [if_neg he]
    apply sum_eq_zero
    intro a _
    by_cases ha : x = a.fst
    · simp [read,← ha,he]
    · simp [start,ha]

theorem same_idem (h : 3 ≤ G.minDegree) : same G * same G = same G := by
  rw [← rs,Matrix.mul_assoc,← Matrix.mul_assoc (start G),sr h,Matrix.one_mul]

theorem prob_zero (h : 3 ≤ G.minDegree) : prob G 0 = 1 := by
  rw [prob,pow_zero,Matrix.mul_one,sr h]

theorem pn (h : 3 ≤ G.minDegree) (n : ℕ) : NN (transition G^n) :=
  ((trans_balanced h).power n).pos

theorem prob_nn (h : 3 ≤ G.minDegree) (n : ℕ) : NN (prob G n) :=
  ((start_nn G).comp (pn h n)).comp (read_nn G)

theorem pa (h : 3 ≤ G.minDegree) (a b : G.Dart) :
    (transition G * same G) a b =
      if b.fst = a.snd then (G.degree a.snd : ℝ)⁻¹ else 0 := by
  have eq (c : G.Dart) :
      transition G a c * same G c b =
        transition G a c * (if b.fst = a.snd then (G.degree a.snd : ℝ)⁻¹ else 0) := by
    by_cases he : c.fst = a.snd
    · simp only [same,of_apply,he]
      try rw [show G.degree c.fst = G.degree a.snd from congrArg (fun x => G.degree x) he]
    · have hz : transition G a c = 0 := if_neg (fun hh => he hh.2)
      simp [hz]
  rw [Matrix.mul_apply]
  simp_rw [eq]
  rw [← sum_mul,(trans_balanced h).rows,one_mul]

theorem smooth (h : 3 ≤ G.minDegree) :
    Below (transition G) ((3/2:ℝ) • (transition G * same G)) := by
  intro a b
  rw [smul_apply,smul_eq_mul,pa h]
  by_cases hh : b ≠ a.symm ∧ b.fst = a.snd
  · rw [if_pos hh.2,show transition G a b = weight G a.snd from if_pos hh]
    exact (inv_bounds h _).2.2
  rw [show transition G a b = 0 from if_neg hh]
  split <;> positivity

theorem smooth_power (h : 3 ≤ G.minDegree) {n : ℕ} (hn : 0 < n) :
    Below (transition G^n) ((3/2:ℝ) • (transition G^n * same G)) := by
  cases n with
  | zero => omega
  | succ n =>
    have hh := Below.left (pn h n) (smooth h)
    rw [Matrix.mul_smul,← Matrix.mul_assoc,← pow_succ] at hh
    exact hh


theorem reset (h : 3 ≤ G.minDegree) (a b : G.Dart) :
    (transition G * same G) a b ≤ transition G a b +
      (if b = a.symm then (G.degree a.snd : ℝ)⁻¹ else 0) := by
  rw [pa h]
  by_cases he : b = a.symm
  · rw [if_pos he]
    subst b
    simpa using (trans_balanced h).pos a a.symm
  rw [if_neg he,add_zero]
  by_cases hv : b.fst = a.snd
  · rw [if_pos hv,show transition G a b = weight G a.snd from if_pos ⟨he,hv⟩]
    exact (inv_bounds h _).2.1
  rw [if_neg hv]
  exact (trans_balanced h).pos _ _

theorem reset_left (h : 3 ≤ G.minDegree) :
    Below (transition G * same G * transition G)
      (transition G^2 + (1/2:ℝ) • same G) := by
  intro a b
  have hh := sum_le_sum (s := (univ : Finset G.Dart))
    (fun c _ => mul_le_mul_of_nonneg_right (reset h a c) ((trans_balanced h).pos c b))
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at hh
  rw [add_apply,smul_apply,smul_eq_mul,pow_two,Matrix.mul_apply,Matrix.mul_apply]
  apply le_trans hh
  apply add_le_add_left
  have hi := smooth h a.symm b
  rw [smul_apply,smul_eq_mul,pa h] at hi
  change _ ≤ 3/2 * same G a b at hi
  have hq := (inv_bounds h a.snd).1
  linarith [mul_le_mul hq hi ((trans_balanced h).pos a.symm b) (by norm_num)]

theorem seam_graph (h : 3 ≤ G.minDegree) (x : V) (i j : ℕ) :
    seamRet G x (i+1) (j+1) ≤ ret G x (i+j+2) + seamRet G x i j / 2 := by
  have hh := Below.right ((pn h j).comp (read_nn G))
    (Below.left ((start_nn G).comp (pn h i)) (reset_left h))
  have hs := hh x x
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,add_apply,
    smul_apply,smul_eq_mul,← rs] at hs
  unfold seamRet prob ret
  unfold prob
  rw [pow_succ _ i,pow_succ' _ j,show i+j+2 = i+(2+j) by omega,pow_add,pow_add]
  simp only [Matrix.mul_assoc] at hs ⊢
  linarith

theorem reset_right (h : 3 ≤ G.minDegree) (n : ℕ) (a : G.Dart) :
    (transition G^(n+1) * same G) a a ≤ (transition G^(n+1)) a a +
      (transition G^n) a a.symm * (G.degree a.fst : ℝ)⁻¹ := by
  have he (c : G.Dart) :
      (transition G * same G) c a ≤ transition G c a +
        (if c = a.symm then (G.degree a.fst : ℝ)⁻¹ else 0) := by
    refine le_trans (reset h c a) ?_
    by_cases hc : c = a.symm
    · subst c; simp
    · have hne : a ≠ c.symm := fun hh => hc (by rw [hh,Dart.symm_symm])
      rw [if_neg hc,if_neg hne]
  have hh := sum_le_sum (s := (univ : Finset G.Dart))
    (fun c _ => mul_le_mul_of_nonneg_left (he c) (pn h n a c))
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true] at hh
  rw [pow_succ,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  exact hh

theorem read_after (h : 3 ≤ G.minDegree) (a : G.Dart) (v : V) :
    (transition G * read G) a v = if a.snd = v then 1 else 0 := by
  have eq (b : G.Dart) : transition G a b * read G b v =
      transition G a b * (if a.snd = v then 1 else 0) := by
    by_cases he : b.fst = a.snd
    · simp [read,he]
    · have hz : transition G a b = 0 := if_neg (fun hh => he hh.2)
      simp [hz]
  rw [Matrix.mul_apply]
  simp_rw [eq]
  rw [← sum_mul,(trans_balanced h).rows,one_mul]

theorem reverse_cost (h : 3 ≤ G.minDegree) (n : ℕ) (hn : 0 < n) (a : G.Dart) :
    (transition G^(n+1)) a a.symm ≤ 3/4 * ret G a.snd n := by
  have h1 := Below.right (pn h n) (smooth h)
  have h2 := Below.left (((trans_balanced h).comp (same_balanced h)).pos :
    NN (transition G * same G)) (smooth_power h hn)
  rw [Matrix.smul_mul,← pow_succ'] at h1
  rw [Matrix.mul_smul] at h2
  specialize h1 a a.symm
  specialize h2 a a.symm
  rw [smul_apply,smul_eq_mul] at h1 h2
  have eq : (transition G * same G * (transition G^n * same G)) a a.symm =
      ret G a.snd n * (G.degree a.snd : ℝ)⁻¹ := by
    rw [← rs,show transition G * (read G * start G) * (transition G^n * (read G * start G)) =
      (transition G * read G) * prob G n * start G by simp only [prob,Matrix.mul_assoc]]
    conv_lhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,read_after h,start,of_apply,ite_mul,one_mul,zero_mul,
      mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,Dart.symm]
    simp [ret]
  rw [eq] at h2
  have hp : 0 ≤ ret G a.snd n := prob_nn h n _ _
  linarith [mul_le_mul_of_nonneg_left (inv_bounds h a.snd).1 hp]

theorem boundary (h : 3 ≤ G.minDegree) {b : ℝ} (n : ℕ) (hn : 0 < n)
    (bound : ∀ y, ret G y n ≤ b) (x : V) :
    ret G x (n+2) ≤ scopedTrace G x (transition G^(n+2)) + 3/4*b := by
  have he (a : G.Dart) (ha : a ∈ univ.filter (fun a : G.Dart => a.fst = x)) :
      (transition G^(n+2) * same G) a a ≤ (transition G^(n+2)) a a +
      (3/4*b) * (G.degree x : ℝ)⁻¹ := by
    apply le_trans (reset_right h (n+1) a)
    apply add_le_add_left
    rw [congrArg (fun y => G.degree y) (mem_filter.mp ha).2]
    exact mul_le_mul_of_nonneg_right ((reverse_cost h n hn a).trans
      (mul_le_mul_of_nonneg_left (bound _) (by norm_num))) (by positivity)
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,dart_fst_fiber_card_eq_degree,
    mul_left_comm,mul_inv_cancel₀,mul_one] at hh
  · rw [← scoped_prob]
    exact hh
  · exact_mod_cast (show G.degree x ≠ 0 by have := large h x; omega)

end
end Erdos64.Tree
