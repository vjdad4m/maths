import WalkDarts

/-!
# Single power-of-two cycles from girth and size
The size bound is on the number of oriented edges. No connectivity,
regularity or bipartiteness assumption enters.
-/

namespace Erdos64.Walks
open Finset Matrix SimpleGraph
noncomputable section

variable {V D : Type*} [Fintype D] [DecidableEq D]
variable {P Q : Kernel D} {G : SimpleGraph V}

theorem one_scale (lab : D → V) (h : Flow P) (q : Balanced Q)
    (step : ∀ a b, 0 < P a b → G.Adj (lab a) (lab b))
    {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c)
    (small : m * ((m+m : ℝ) + (m+m : ℝ))^2 * c ≤ 1)
    (bound : ∀ i, 0 < i → i ≤ m+m → ∀ x y, mask lab (P^i) x y ≤ c * Q x y)
    (forbid : ∀ x (p : G.Walk x x), p.IsCycle → p.length ≠ m+m+(m+m)) :
    m * energy (P^(m+m-1)) ≤ 8 * energy (P^(m-1)) := by
  have coll := risk_bound lab h q hc (by omega : m-1+(m-1) ≤ m+m) bound
  have walk := no_cycle lab h step (by omega : 3 ≤ m+m+(m+m)) forbid
  have low := h.trace_lower (m+m-1)
  have loss := h.telescope (m-1) m
  rw [show m-1+m = m+m-1 by omega] at loss
  rw [show m+m-1+1 = m+m by omega] at low loss
  rw [Nat.cast_add] at coll
  have top := mul_le_mul_of_nonneg_left ((low.trans walk).trans coll) (Nat.cast_nonneg m)
  linarith [mul_le_mul_of_nonneg_right small (energy_pos (P^(m-1)))]

theorem cost {r j : ℕ} (hr : 3*j+14 ≤ r) :
    let m : ℝ := 2^(j+3)
    m * ((m+m)+(m+m))^2 * (2/2^r) ≤ 1 := by
  dsimp only
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = (2:ℝ)^(3*j+14) := by
      rw [show 3*j+14 = (j+3)*3+5 by omega,pow_add (2:ℝ) ((j+3)*3) 5,pow_mul]
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr

theorem upper_zero (h : Flow P) (a : ℕ) : energy (P^a) ≤ Fintype.card D := by
  have hh : energy (P^a) ≤ energy (P^0) := h.decay (Nat.zero_le a)
  rw [pow_zero,← inner_self (1 : Kernel D),transpose_one,Matrix.one_mul,trace_one] at hh
  simpa only [nsmul_eq_mul,mul_one] using hh

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem darts_nonempty (h : 3 ≤ G.minDegree) : Nonempty G.Dart := by
  cases isEmpty_or_nonempty V with
  | inl hh => simp [G.minDegree_of_isEmpty] at h
  | inr hh =>
    obtain ⟨x⟩ := hh
    obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by have := large h x; omega)
    exact ⟨⟨(x,y),hy⟩⟩

variable {F : SimpleGraph V} [DecidableRel F.Adj]

theorem scale (h : 3 ≤ G.minDegree) {r j : ℕ} (g : Long F r) (hr : 3*j+14 ≤ r)
    (forbid : ∀ x (p : F.Walk x x), p.IsCycle → p.length ≠ 2^(j+5)) :
    (2:ℝ)^j * energy (live G F^(2^(j+4)-1)) ≤ energy (live G F^(2^(j+3)-1)) := by
  let m := 2^(j+3)
  have hm : 0 < m := by unfold m; positivity
  have hm' : m+m = 2^(j+4) := by unfold m; rw [pow_succ _ (j+3)]; omega
  have hl : m+m+(m+m) = 2^(j+5) := by rw [hm',pow_succ _ (j+4)]; omega
  have step (a b : G.Dart) (hab : 0 < live G F a b) : F.Adj a.fst b.fst := by
    rw [(supported hab).1]
    exact (both_edges hab).1
  have small : m * ((m+m : ℝ)+(m+m : ℝ))^2 * (2/2^r) ≤ 1 := by
    simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using cost hr
  have hh := one_scale (fun d : G.Dart => d.fst) (live_flow h F) (same_balanced h)
    step hm (by positivity) small (fun i hi _ => returns h g i hi) (by rwa [hl])
  rw [hm'] at hh
  unfold m at hh
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) j 3] at hh
  linarith

theorem iteration (h : 3 ≤ G.minDegree) {r k : ℕ} (g : Long F r) (hr : 3*k+14 ≤ r)
    (forbid : ∀ j, 1 ≤ j → j ≤ k → ∀ x (p : F.Walk x x), p.IsCycle → p.length ≠ 2^(j+5)) :
    (2:ℝ)^(k*(k+1)/2) * energy (live G F^(2^(k+4)-1)) ≤ Fintype.card G.Dart := by
  induction k with
  | zero =>
    rw [zero_mul,Nat.zero_div,pow_zero,one_mul]
    exact upper_zero (live_flow h F) _
  | succ k ih =>
    have step := scale h g hr (forbid (k+1) (by omega) le_rfl)
    have eq : (k+1)*(k+1+1)/2 = k*(k+1)/2+(k+1) := by
      rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by ring]
      omega
    rw [eq,pow_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left step (by positivity)).trans
      (ih (by omega) (fun j hj hj' => forbid j hj (by omega)))

omit [DecidableEq V] in
/-- A single cycle, with exponent in the interval [6, k+5]. -/
theorem single (h : 3 ≤ G.minDegree) (k : ℕ)
    (size : Fintype.card G.Dart < 2^(k*(k+1)/2))
    (g : Long G (3*k+14)) :
    ∃ (e : ℕ) (v : V) (p : G.Walk v v), 6 ≤ e ∧ e ≤ k+5 ∧ p.IsCycle ∧ p.length = 2^e := by
  classical
  by_contra hn
  have forbid : ∀ j, 1 ≤ j → j ≤ k → ∀ x (p : G.Walk x x), p.IsCycle → p.length ≠ 2^(j+5) :=
    fun j hj hj' x p hc hl => hn ⟨j+5,x,p,by omega,by omega,hc,hl⟩
  letI := darts_nonempty h
  have hh := iteration h g le_rfl forbid
  have same_walk : live G G = transition G := by
    ext a b
    exact if_pos ⟨a.adj,b.adj⟩
  rw [same_walk] at hh
  have ll := ((trans_balanced h).power (2^(k+4)-1)).lower
  have gt : (Fintype.card G.Dart : ℝ) < 2^(k*(k+1)/2) := by exact_mod_cast size
  exact (not_le_of_gt gt) ((le_mul_of_one_le_right (by positivity) ll).trans hh)

end
end Erdos64.Walks

namespace Erdos64.Walks
open Finset SimpleGraph

/-- Deleting few darts in reverse pairs. There is no lower bound on
the degrees in F. We can replace F by any subgraph of G. -/
theorem robust {V : Type*} (G F : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableRel F.Adj] (h : 3 ≤ G.minDegree) (k : ℕ)
    (size : 4 * Fintype.card G.Dart < 2^(k*(k+1)/2))
    (few : 4 * (univ.filter (fun a : G.Dart => ¬ F.Adj a.fst a.snd)).card *
      (2^(k+4)-1) ≤ Fintype.card G.Dart)
    (g : Long F (3*k+14)) :
    ∃ (e : ℕ) (v : V) (p : F.Walk v v), 6 ≤ e ∧ e ≤ k+5 ∧ p.IsCycle ∧ p.length = 2^e := by
  classical
  by_contra hn
  have forbid : ∀ j, 1 ≤ j → j ≤ k → ∀ x (p : F.Walk x x), p.IsCycle → p.length ≠ 2^(j+5) :=
    fun j hj hj' x p hc hl => hn ⟨j+5,x,p,by omega,by omega,hc,hl⟩
  letI := darts_nonempty h
  have hh := iteration h g le_rfl forbid
  have ll : 1 ≤ 4 * energy (live G F^(2^(k+4)-1)) :=
    survive_energy (fun a : G.Dart => F.Adj a.fst a.snd) (trans_balanced h) _ few
  have gt : 4 * (Fintype.card G.Dart : ℝ) < 2^(k*(k+1)/2) := by exact_mod_cast size
  linarith [mul_le_mul_of_nonneg_left ll (by positivity : (0:ℝ) ≤ 2^(k*(k+1)/2))]

end Erdos64.Walks

#print axioms Erdos64.Walks.cut_flow
#print axioms Erdos64.Walks.survive_energy
#print axioms Erdos64.Walks.robust


namespace Erdos64.Walks
open SimpleGraph

/-- The order-only version with the target conclusion. -/
theorem single_of_order {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h : G.minDegree ≥ 3) (k : ℕ) (size : Fintype.card V ^ 2 ≤ 2^(k*(k+1)/2))
    (g : ∀ x (p : G.Walk x x), p.IsCycle → 6*k+28 < p.length) :
    ∃ (e : ℕ) (v : V) (p : G.Walk v v), e ≥ 2 ∧ p.IsCycle ∧ p.length = 2^e := by
  haveI := darts_nonempty h
  have lt : Fintype.card G.Dart < Fintype.card (V × V) := by
    refine Fintype.card_lt_of_injective_not_surjective Dart.toProd Dart.toProd_injective ?_
    intro hs
    obtain ⟨d⟩ := ‹Nonempty G.Dart›
    obtain ⟨e,he⟩ := hs (d.fst,d.fst)
    exact e.fst_ne_snd ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
  rw [Fintype.card_prod,← sq] at lt
  obtain ⟨e,v,p,he,_,hc,hp⟩ := single h k (lt.trans_le size)
    (fun x c hc => by have := g x c hc; omega)
  exact ⟨e,v,p,by omega,hc,hp⟩

end Erdos64.Walks

#print axioms Erdos64.Walks.Flow.trace_lower
#print axioms Erdos64.Walks.witness
#print axioms Erdos64.Walks.risk_bound
#print axioms Erdos64.Walks.returns
#print axioms Erdos64.Walks.single
#print axioms Erdos64.Walks.single_of_order
