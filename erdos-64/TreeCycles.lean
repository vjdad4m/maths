import TreeGraph
import TreeSurplus

/-!
# From a return surplus to one simple cycle
-/

namespace Erdos64.Tree
open Finset Matrix SimpleGraph Walks
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def gap (d : ℕ) := mask (fun a : G.Dart => a.fst) (transition G^d)
def diagRet (d : ℕ) : Kernel V := diagonal (fun x => ret G x d)

theorem final_entry (B : Kernel V) (x : V) (a : G.Dart) :
    (B * start G) x a = B x a.fst * (G.degree a.fst : ℝ)⁻¹ := by
  simp [Matrix.mul_apply,start,mul_ite]

theorem start_gap (d : ℕ) (x : V) (a : G.Dart) :
    (start G * gap G d) x a = if x = a.fst then (start G * transition G^d) x a else 0 := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  by_cases hx : x = a.fst
  · rw [if_pos hx]
    apply sum_congr rfl
    intro b _
    by_cases he : x = b.fst
    · simp [gap,mask,he.symm.trans hx]
    · simp [start,he]
  · rw [if_neg hx]
    apply sum_eq_zero
    intro b _
    by_cases he : x = b.fst
    · have hne : b.fst ≠ a.fst := fun hh => hx (he.trans hh)
      simp [gap,mask,hne]
    · simp [start,he]

variable {G}

theorem gap_nn (h : 3 ≤ G.minDegree) (d : ℕ) : NN (gap G d) := by
  intro i j
  simp only [gap,mask,of_apply]
  split
  · exact pn h d i j
  · exact le_rfl

theorem diag_nn (h : 3 ≤ G.minDegree) (d : ℕ) : NN (diagRet G d) := by
  intro i j
  by_cases he : i = j
  · subst j
    rw [diagRet,diagonal_apply_eq]
    exact prob_nn h d i i
  · simp [diagRet,he]

theorem tail_bound (h : 3 ≤ G.minDegree) (j : ℕ) :
    Below (start G * transition G^j) ((3/2:ℝ) • (prob G j * start G)) := by
  by_cases hj : 0 < j
  · have hh := Below.left (start_nn G) (smooth_power h hj)
    rw [Matrix.mul_smul,← rs,← Matrix.mul_assoc,← Matrix.mul_assoc] at hh
    exact hh
  rw [show j = 0 by omega,pow_zero,prob_zero h,Matrix.mul_one,Matrix.one_mul]
  intro x a
  rw [smul_apply,smul_eq_mul]
  linarith [start_nn G x a]

theorem start_gap_bound (h : 3 ≤ G.minDegree) (d : ℕ) :
    Below (start G * gap G d) ((3/2:ℝ) • (diagRet G d * start G)) := by
  intro x a
  rw [start_gap,smul_apply,smul_eq_mul,diagRet,diagonal_mul]
  by_cases he : x = a.fst
  · subst x
    have hh := tail_bound h d a.fst a
    rw [smul_apply,smul_eq_mul,final_entry] at hh
    simpa only [ret,start,of_apply,if_true] using hh
  · simp [start,he]

theorem smooth_gap (h : 3 ≤ G.minDegree) {i : ℕ} (hi : 0 < i) (d j : ℕ) :
    Below (transition G^i * gap G d * transition G^j)
      ((27/8:ℝ) • ((transition G^i * read G * diagRet G d * prob G j) * start G)) := by
  let X := transition G^i * read G
  have hx : NN X := (pn h i).comp (read_nn G)
  have f1 := Below.right (pn h j) (Below.right (gap_nn h d) (smooth_power h hi))
  rw [← rs,← Matrix.mul_assoc,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc (transition G^i * read G)] at f1
  have f2 := Below.right (pn h j) (Below.left hx (start_gap_bound h d))
  rw [Matrix.mul_smul,Matrix.smul_mul]
    at f2
  have f3 := Below.left (hx.comp (diag_nn h d)) (tail_bound h j)
  rw [Matrix.mul_smul] at f3
  intro a b
  specialize f1 a b
  specialize f2 a b
  specialize f3 a b
  unfold X at *
  simp only [smul_apply,smul_eq_mul,Matrix.mul_assoc] at f1 f2 f3 ⊢
  linarith

theorem local_pair (h : 3 ≤ G.minDegree) {i : ℕ} (hi : 0 < i) (d j : ℕ)
    (x : V) {c : ℝ} (hc : ∀ y, ret G y d * seamRet G x i j ≤ c) :
    scopedTrace G x (transition G^i * gap G d * transition G^j) ≤ 27/8*c := by
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image (univ : Finset V)
    (fun u => ret G u d) ⟨x,mem_univ _⟩
  have hh : (prob G i * diagRet G d * prob G j) x x ≤ ret G y d * seamRet G x i j := by
    rw [seamRet,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro v _
    rw [diagRet,mul_diagonal]
    have hu : ret G v d ≤ ret G y d := hy _ (mem_univ _)
    linarith [mul_le_mul_of_nonneg_right hu
      (mul_nonneg (prob_nn h i x v) (prob_nn h j v x))]
  let M := transition G^i * read G * diagRet G d * prob G j
  calc
    _ ≤ 27/8 * scopedTrace G x (M * start G) := by
      rw [scopedTrace,scopedTrace,mul_sum]
      exact sum_le_sum fun a _ => smooth_gap h hi d j a a
    _ ≤ _ := by
      rw [scoped_end]
      unfold M
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh.trans (hc y)) (by norm_num)


theorem live_same (G : SimpleGraph V) [DecidableRel G.Adj] :
    live G G = transition G := by
  ext a b
  exact if_pos ⟨a.adj,b.adj⟩

theorem gap_zero (h : 3 ≤ G.minDegree) {t : ℕ} (ht : Long G t)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 2*t) : gap G d = 0 := by
  cases d with
  | zero => omega
  | succ n =>
    ext a b
    simp only [gap,mask,of_apply,zero_apply]
    split
    · rename_i he
      apply le_antisymm _ (pn h _ _ _)
      apply le_of_not_gt
      intro hp
      rw [← live_same G] at hp
      obtain ⟨p,_,hm⟩ := short_path h ht hd' hp
      rw [he] at hm
      exact hm p.end_mem_support
    · rfl

theorem short_ret (h : 3 ≤ G.minDegree) {t : ℕ} (ht : Long G t)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 2*t) (x : V) : ret G x d = 0 := by
  rw [ret,prob,Matrix.mul_apply]
  apply sum_eq_zero
  intro a _
  have hh := start_gap G d x a
  rw [gap_zero h ht hd hd',Matrix.mul_zero,zero_apply] at hh
  by_cases he : x = a.fst
  · rw [if_pos he] at hh
    rw [← hh,zero_mul]
  · simp [read,Ne.symm he]

theorem any_pair (h : 3 ≤ G.minDegree) {t L : ℕ} (ht : Long G t)
    {c : ℝ} (hc : 0 ≤ c) {x : V}
    (bound : ∀ y d i j, 2*t ≤ d → 2*t ≤ i+j → i+j+d = L →
      ret G y d * seamRet G x i j ≤ c)
    {i d j : ℕ} (hi : 0 < i) (hd : 0 < d) (hl : i+j+d = L) :
    scopedTrace G x (transition G^i * gap G d * transition G^j) ≤ 27/8*c := by
  by_cases h1 : d ≤ 2*t
  · rw [gap_zero h ht hd h1,Matrix.mul_zero,Matrix.zero_mul]
    simp only [scopedTrace,zero_apply,sum_const_zero]
    positivity
  by_cases h2 : i+j ≤ 2*t
  · have hh : (transition G^i * gap G d * transition G^j).trace = 0 := by
      rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,← pow_add]
      unfold gap
      rw [rotate_mask]
      rw [show mask (fun a : G.Dart => a.fst) (transition G^(j+i)) = 0 from
        gap_zero h ht (by omega) (by omega),Matrix.zero_mul,trace_zero]
    apply le_trans _ (show (0:ℝ) ≤ 27/8*c by positivity)
    rw [← hh]
    have hn := ((pn h i).comp (gap_nn h d)).comp (pn h j)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hn a a)
  exact local_pair h hi d j x (fun y => bound y _ _ _ (by omega) (by omega) hl)

theorem trace_sum {I : Type*} (x : V) (s : Finset I) (f : I → Kernel G.Dart) :
    scopedTrace G x (∑ i ∈ s, f i) = ∑ i ∈ s, scopedTrace G x (f i) := by
  simp only [scopedTrace,Matrix.sum_apply]
  rw [sum_comm]

theorem trace_add (x : V) (X Y : Kernel G.Dart) :
    scopedTrace G x (X + Y) = scopedTrace G x X + scopedTrace G x Y := by
  simp only [scopedTrace,add_apply,sum_add_distrib]

theorem repeated (h : 3 ≤ G.minDegree) {t L : ℕ} (ht : Long G t)
    {c : ℝ} (hc : 0 ≤ c) {x : V}
    (bound : ∀ y d i j, 2*t ≤ d → 2*t ≤ i+j → i+j+d = L →
      ret G y d * seamRet G x i j ≤ c) :
    scopedTrace G x (risk (transition G) (fun a : G.Dart => a.fst) L) ≤
      27/8 * (L:ℝ)^2 * c := by
  let P := transition G
  let lab := fun a : G.Dart => a.fst
  have count (i n : ℕ) (hi : 0 < i) (len : i+n = L) :
      scopedTrace G x (P^i * prior P lab n) ≤ L*(27/8*c) := by
    rw [priors,Finset.mul_sum,trace_sum]
    calc
      _ ≤ ∑ _j ∈ range n, 27/8*c := by
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [← Matrix.mul_assoc]
        exact any_pair h ht hc bound hi (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ L by omega)) (by positivity)
  have total (i n : ℕ) (len : i+n = L) :
      scopedTrace G x (P^i * risk P lab n) ≤ n * (L*(27/8*c)) := by
    induction n generalizing i with
    | zero => simp [risk,scopedTrace]
    | succ n ih =>
      rw [risk,← Matrix.mul_assoc,← pow_succ,Matrix.mul_add,trace_add,Nat.cast_succ,
        add_mul,one_mul,add_comm]
      exact add_le_add (ih _ (by omega)) (count _ _ (by omega) (by omega))
  have hh := total 0 L (by omega)
  rw [pow_zero,Matrix.one_mul] at hh
  unfold P lab at hh
  linarith


theorem covered (h : 3 ≤ G.minDegree) (x : V)
    {n : ℕ} (len : 3 ≤ n)
    (forbid : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ n) :
    scopedTrace G x (transition G^n) ≤
      scopedTrace G x (risk (transition G) (fun a : G.Dart => a.fst) n) := by
  let lab := fun a : G.Dart => a.fst
  have flow : Nonempty (Flow (transition G)) := by
    rw [← live_same G]
    exact ⟨live_flow h G⟩
  obtain ⟨fl⟩ := flow
  have step (a b : G.Dart) (hab : 0 < transition G a b) : G.Adj (lab a) (lab b) := by
    rw [← live_same G] at hab
    unfold lab
    rw [(supported hab).1]
    exact a.adj
  have empty (m : ℕ) : visit (transition G) lab 0 m = 0 := by
    induction m with
    | zero => rfl
    | succ k ih => simp [visit,ih]
  apply sum_le_sum
  intro i _
  apply le_of_not_gt
  intro hh
  obtain ⟨p,hp,hq,_⟩ := witness lab fl step n i i 0 (by rw [empty,zero_apply,add_zero]; exact hh)
  exact forbid _ p (close p (hp.symm ▸ len) hq) hp

omit [DecidableEq V] in
def stationary (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.degree x : ℝ) / Fintype.card G.Dart

omit [DecidableEq V] in
theorem mass_one (h : 3 ≤ G.minDegree) : ∑ x, stationary G x = 1 := by
  haveI := darts_nonempty h
  have hp : (Fintype.card G.Dart : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold stationary
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← Nat.cast_sum,← G.dart_card_eq_sum_degrees,mul_inv_cancel₀ hp]

/-- The return argument uses a finite moment identity supplied by TreeWalks.lean. -/
theorem single_of_moments (h : 3 ≤ G.minDegree) {L t : ℕ} {u W B : ℝ} (s : Scale L t u W B)
    (supply : Supply L u (stationary G) (seamRet G))
    (g : ∀ x (p : G.Walk x x), p.IsCycle → t < p.length)
    (spec : ∀ x, Moments L (ret G x) (stationary G x)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L := by
  classical
  haveI : Nonempty V := by
    obtain ⟨a⟩ := darts_nonempty h
    exact ⟨a.fst⟩
  have hl := s.len
  obtain ⟨a,eq⟩ := s.twice
  have ht : Long G a := fun x p hp => by have := g x p hp; omega
  have hs : ∀ x, ret G x t = 0 := short_ret h ht s.short eq.le
  obtain ⟨x,b,c,hc,hb,hc',high⟩ := surplus s (ret G) (seamRet G)
    (stationary G) supply spec (fun x d => prob_nn h d x x) hs
    (fun x i _ => by rw [seamRet,prob_zero h,Matrix.one_mul]; rfl)
    (fun x i _ => by rw [seamRet,prob_zero h,Matrix.mul_one]; rfl)
    (fun x i j _ => seam_graph h x i j)
  have bd := boundary h (L-2) (by omega) hb x
  rw [show L-2+2 = L by omega] at bd
  by_contra hn
  have forbid : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ L :=
    fun v p hp hl => hn ⟨v,p,hp,hl⟩
  have r := repeated h ht hc (L := L) (x := x)
    (fun y d i j hd hi hh => hc' y d i j (by omega) (by omega) hh)
  exact (not_le_of_gt high) (by linarith [covered h x (by omega) forbid])

end
end Erdos64.Tree

#print axioms Erdos64.Tree.seam_graph
#print axioms Erdos64.Tree.boundary
#print axioms Erdos64.Tree.repeated
#print axioms Erdos64.Tree.single_of_moments
