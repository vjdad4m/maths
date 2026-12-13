import ClawFree

/-!
Length and counting inequalities used in Chords.md. The circle geometry,
greedy selection of disjoint arcs and graph-theoretic hypotheses are on paper.
-/

namespace Erdos64.ClawFree

/-- A permitted length at most p must be strictly below 2p/3.
Between p/3 and p it must be strictly above p/2. -/
theorem gap {k x : ℕ} (h : permitted x) (le : x ≤ 2^k) :
    3*x < 2*2^k ∧ (2^k ≤ 3*x → 2^k < 2*x) := by
  have h1 := h (k+1)
  have h2 := h k
  rw [pow_succ] at h1
  omega

/-- Shortening by at most the initial slack cannot cross the gap. -/
theorem shortcut (k δ z w : ℕ) (hδ : 3*δ < 2^k)
    (hz : 2^k < z) (hw : z ≤ w + δ) (hp : permitted w) : 2^k < w := by
  by_contra! h
  have := gap hp h
  omega

/-- The imbalance N - 2d of a long chord is small. -/
theorem imbalance (k δ n d : ℕ) (hn : n = 2^k + δ) (hδ : δ < d)
    (hd : 2*d ≤ n) (h1 : permitted (d+1)) (h2 : permitted (n-d+1)) :
    n - 2*d ≤ δ ∧ 3*(n - 2*d) + 3*δ + 6 < 2^k := by
  have even : 2 ∣ 2^k := by
    cases k with
    | zero => simp only [pow_zero] at hn; omega
    | succ k => rw [pow_succ]; exact dvd_mul_left _ _
  have hi := (gap (k := k) h2 (by omega)).1
  have hj : 2^k < 2*(d+1) := by
    by_contra! hx
    have tmp := h1 k hx
    omega
  omega

/-- Strict alternation in doubled coordinates. Each of d and e can
be either the short or long distance between its endpoints. -/
theorem alternate (n δ w s d e : ℕ) (hw : w ≤ δ)
    (hs : δ < s) (hs' : 2*s ≤ n)
    (hd : n ≤ 2*d+w ∧ 2*d ≤ n+w) (he : n ≤ 2*e+w ∧ 2*e ≤ n+w) :
    e < s+d ∧ s < d+e ∧ d < s+e ∧ s+d+e < 2*n := by omega

/-- Beyond the near range, the two complementary crossing cycles
force the centres apart. -/
theorem separated (k δ n s : ℕ) (hn : n = 2^k + δ) (hs : δ+1 < s)
    (hs' : 2*s ≤ n) (h1 : permitted (s+2)) (h2 : permitted (n-s+2)) :
    2^k + 3*δ + 6 < 3*s ∧ 2^k ≤ 2*s+2 := by
  have even : 2 ∣ 2^k := by
    cases k with
    | zero => simp only [pow_zero] at hn; omega
    | succ k => rw [pow_succ]; exact dvd_mul_left _ _
  have hi := (gap (k := k) h2 (by omega)).1
  have hj : 2^k < 2*(s+2) := by
    by_contra! hx
    have tmp := h1 k hx
    omega
  omega

theorem near_transitive (p δ s : ℕ) (h : 3*δ < p)
    (hs : s ≤ 2*(δ+1)) (far : δ+1 < s → p + 3*δ + 6 < 3*s) :
    s ≤ δ+1 := by omega

/-- Three separate classes would need more than the circumference. -/
theorem at_most_two (p δ a b c : ℕ) (ha : p+3*δ+6 < 3*a)
    (hb : p+3*δ+6 < 3*b) (hc : p+3*δ+6 < 3*c)
    (hs : a+b+c = p+δ) : False := by omega

/-- S and B count short and balanced endpoints. T is the sum of
the lengths of the arcs spanning the centre classes. -/
theorem exposed (p δ n S B T W : ℕ)
    (hn : n = p+δ) (hs : 3*S ≤ 8*(δ-1)) (hp : 0 < δ) (hd : 3*δ < p)
    (classes :
      B = 0 ∨
      (W ≤ δ ∧ 3*W + 3*δ + 6 < p ∧
        ((T ≤ δ+1 ∧ B ≤ T+W+2) ∨
         (3*T + 3*δ + 12 < p ∧ T ≤ δ+2 ∧ B ≤ T+2*W+4)))) :
    n < 12*(n-S-B) := by omega

theorem circumference (n m e : ℕ) (h : n < 12*e)
    (hv : n ≤ m) (he : e ≤ 3*(m-n)) : 37*n < 36*m := by omega

#print axioms gap
#print axioms shortcut
#print axioms imbalance
#print axioms alternate
#print axioms separated
#print axioms near_transitive
#print axioms at_most_two
#print axioms exposed
#print axioms circumference
end Erdos64.ClawFree
