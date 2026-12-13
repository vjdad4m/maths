import WalkEnergy
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Counting walks that repeat a vertex
The labels at times 1 through n are tested. This leaves the initial vertex
free to agree with the final one when the walk closes.
-/

namespace Erdos64.Walks
open Finset Matrix SimpleGraph
open scoped Classical
noncomputable section

variable {V D : Type*} [Fintype D] [DecidableEq D]
variable (P : Kernel D) (lab : D → V)

def visit (f : V → ℕ) : ℕ → Kernel D
  | 0 => 0
  | n+1 => P * (diagonal (fun a => (f (lab a) : ℝ)) * P^n + visit f n)

def mark (v : V) : V → ℕ := fun w => if v = w then 1 else 0

def prior (n : ℕ) : Kernel D := Matrix.of fun a b => visit P lab (mark (lab a)) n a b

def risk : ℕ → Kernel D
  | 0 => 0
  | n+1 => P * (prior P lab n + risk n)

variable {P}

theorem visit_add (P : Kernel D) (f g : V → ℕ) (n : ℕ) :
    visit P lab (f+g) n = visit P lab f n + visit P lab g n := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    simp only [visit,Pi.add_apply,Nat.cast_add,← diagonal_add,Matrix.add_mul,ih,
      Matrix.mul_add]
    exact add_add_add_comm _ _ _ _

theorem visit_pos (h : Balanced P) (f : V → ℕ) (n : ℕ) (a b : D) :
    0 ≤ visit P lab f n a b := by
  induction n generalizing a with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit,Matrix.mul_apply]
    apply sum_nonneg
    intro i _
    rw [add_apply,diagonal_mul]
    exact mul_nonneg (h.pos a i) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ((h.power n).pos i b)) (ih i))

theorem risk_pos (h : Balanced P) (n : ℕ) (a b : D) :
    0 ≤ risk P lab n a b := by
  induction n generalizing a with
  | zero => simp [risk]
  | succ n ih =>
    rw [risk,Matrix.mul_apply]
    exact sum_nonneg fun i _ => mul_nonneg (h.pos a i)
      (add_nonneg (visit_pos lab h (mark (lab i)) n i b) (ih i))

variable {G : SimpleGraph V}

theorem witness (h : Balanced P) (step : ∀ a b, 0 < P a b → G.Adj (lab a) (lab b))
    (n : ℕ) (a b : D) (f : V → ℕ)
    (over : risk P lab n a b + visit P lab f n a b < (P^n) a b) :
    ∃ p : G.Walk (lab a) (lab b), p.length = n ∧ p.support.tail.Nodup ∧
      ∀ v ∈ p.support.tail, f v = 0 := by
  induction n generalizing a f with
  | zero =>
    by_cases hab : a = b
    · subst a
      exact ⟨.nil,by simp⟩
    · simp [risk,visit,Matrix.one_apply,hab] at over
  | succ n ih =>
    rw [risk,visit,pow_succ',Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,
      ← sum_add_distrib] at over
    obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt over
    simp only [add_apply,diagonal_mul,← mul_add] at hi
    have ha : 0 < P a i := (h.pos a i).lt_of_ne (by
      intro hi0
      rw [← hi0,zero_mul,zero_mul] at hi
      exact lt_irrefl _ hi)
    have ht := lt_of_mul_lt_mul_left hi ha.le
    have hu : 0 ≤ prior P lab n i b := visit_pos lab h (mark (lab i)) n i b
    have hv := visit_pos lab h f n i b
    have hw := risk_pos lab h n i b
    have hz : f (lab i) = 0 := by
      by_contra hn
      have hh : (1:ℝ) ≤ f (lab i) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      linarith [le_mul_of_one_le_left ((h.power n).pos i b) hh]
    have hn : risk P lab n i b + visit P lab (f + mark (lab i)) n i b < (P^n) i b := by
      rw [visit_add,add_apply]
      change _ + (_ + prior P lab n i b) < _
      rw [hz,Nat.cast_zero] at ht
      linarith
    obtain ⟨p,hp,hnod,havoid⟩ := ih i (f + mark (lab i)) hn
    refine ⟨.cons (step a i ha) p,by simp [hp],?_,?_⟩
    · simp only [Walk.support_cons,List.tail_cons]
      rw [p.support_eq_cons,List.nodup_cons]
      exact ⟨fun hm => by simpa [mark] using havoid (lab i) hm,hnod⟩
    · simp only [Walk.support_cons,List.tail_cons]
      rw [p.support_eq_cons]
      intro v hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hz
      · exact (Nat.add_eq_zero_iff.mp (havoid v hm)).1

theorem close {x : V} (p : G.Walk x x) (len : 3 ≤ p.length) (hn : p.support.tail.Nodup) :
    p.IsCycle := by
  cases p with
  | nil => simp at len
  | @cons _ y _ h p =>
    simp only [Walk.support_cons,List.tail_cons] at hn
    rw [Walk.cons_isCycle_iff]
    refine ⟨Walk.IsPath.mk' hn,?_⟩
    cases p with
    | nil => simp at len
    | @cons _ z _ k q =>
      simp only [Walk.length_cons] at len
      simp only [Walk.support_cons,List.nodup_cons] at hn
      rw [Walk.edges_cons,List.mem_cons]
      rintro (he | he)
      · have heq : x = z := by
          rcases Sym2.eq_iff.mp he with hh | hh
          · exact (h.ne hh.1).elim
          · exact hh.1
        subst z
        rw [q.support_eq_cons,List.nodup_cons] at hn
        exact hn.2.1 (Walk.end_mem_tail_support (by
          intro hem
          simp [hem.eq_nil] at len))
      · exact hn.1 (q.snd_mem_support_of_mem_edges he)

theorem no_cycle (h : Balanced P) (step : ∀ a b, 0 < P a b → G.Adj (lab a) (lab b))
    {n : ℕ} (len : 3 ≤ n)
    (forbid : ∀ x (p : G.Walk x x), p.IsCycle → p.length ≠ n) :
    (P^n).trace ≤ (risk P lab n).trace := by
  have zero : visit P lab 0 n = 0 := by
    clear forbid len
    induction n with
    | zero => rfl
    | succ k ih => simp [visit,ih]
  apply sum_le_sum
  intro i _
  simp only [diag_apply]
  apply le_of_not_gt
  intro hh
  obtain ⟨p,hp,hq,_⟩ := witness lab h step n i i 0 (by simpa [zero] using hh)
  exact forbid _ p (close p (hp.symm ▸ len) hq) hp


theorem visits (P : Kernel D) (f : V → ℕ) (n : ℕ) : visit P lab f n =
    ∑ i ∈ range n, (P^(i+1) * diagonal (fun a => (f (lab a) : ℝ))) * P^(n-(i+1)) := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit,ih,Matrix.mul_add,Finset.mul_sum,sum_range_succ',add_comm]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.zero_add,pow_one,Matrix.mul_assoc]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ' P (i+1)]
    simp only [Matrix.mul_assoc]

def mask (lab : D → V) (X : Kernel D) : Kernel D :=
  Matrix.of fun a b => if lab a = lab b then X a b else 0

theorem priors (P : Kernel D) (n : ℕ) : prior P lab n =
    ∑ i ∈ range n, mask lab (P^(i+1)) * P^(n-(i+1)) := by
  ext a b
  simp only [prior,of_apply,visits,Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [mask,of_apply,mul_diagonal,mark]
  apply sum_congr rfl
  intro j _
  by_cases hh : lab a = lab j <;> simp [hh]

omit [DecidableEq D] in
theorem rotate_mask (X Y : Kernel D) :
    (mask lab X * Y).trace = (mask lab Y * X).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,mask,of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hh : lab i = lab j
  · simp [hh,mul_comm]
  · simp [hh,Ne.symm hh]

variable {Q : Kernel D} {c : ℝ}

theorem collision_gap (h : Balanced P) (q : Balanced Q) (hc : 0 ≤ c)
    {t a : ℕ} (ht : a+a ≤ t)
    (bound : ∀ i, 0 < i → i ≤ t → ∀ x y, mask lab (P^i) x y ≤ c * Q x y)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (sum : i+j = t+t) :
    (mask lab (P^i) * P^j).trace ≤ c * energy (P^a) := by
  have small (r s : ℕ) (hr : 0 < r) (hr' : r ≤ t) (hs : t ≤ s) :
      (mask lab (P^r) * P^s).trace ≤ c * energy (P^a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.mixed_trace q (ht.trans hs)) hc)
    simp only [trace,diag_apply,Matrix.mul_apply,mul_sum,← mul_assoc]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (bound r hr hr' x y) ((h.power s).pos y x)
  by_cases ii : i ≤ t
  · exact small i j hi ii (by omega)
  · rw [rotate_mask]
    exact small j i hj (by omega) (by omega)

theorem risk_bound (h : Balanced P) (q : Balanced Q) (hc : 0 ≤ c)
    {t a : ℕ} (ht : a+a ≤ t)
    (bound : ∀ i, 0 < i → i ≤ t → ∀ x y, mask lab (P^i) x y ≤ c * Q x y) :
    (risk P lab (t+t)).trace ≤ (t+t : ℝ)^2 * c * energy (P^a) := by
  let B := c * energy (P^a)
  have nn : 0 ≤ B := mul_nonneg hc (energy_pos _)
  have count (n k : ℕ) (hk : 0 < k) (sz : n+k = t+t) :
      (prior P lab n * P^k).trace ≤ (t+t : ℝ) * B := by
    rw [priors,Finset.sum_mul,trace_sum]
    calc
      _ ≤ ∑ _i ∈ range n, B := by
        apply sum_le_sum
        intro i hi
        rw [mem_range] at hi
        rw [Matrix.mul_assoc,← pow_add]
        exact collision_gap lab h q hc ht bound (by omega) (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ nn
        exact_mod_cast (show n ≤ t+t by omega)
  have total (n k : ℕ) (sz : n+k = t+t) :
      (risk P lab n * P^k).trace ≤ n * ((t+t : ℝ) * B) := by
    induction n generalizing k with
    | zero => simp [risk]
    | succ n ih =>
      rw [risk,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,← pow_succ,
        Matrix.add_mul,trace_add,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add (ih (k+1) (by omega)) (count n (k+1) (by omega) (by omega))
  have hh := total (t+t) 0 (by omega)
  rw [pow_zero,Matrix.mul_one,Nat.cast_add] at hh
  unfold B at hh
  linarith

end
end Erdos64.Walks
