import ClawFree

/-!
Numerical part of the unbounded short-factor obstruction in Rings.md.
The existence of a ring, and the graph interpretation of the allowed
turns, are hypotheses of this part of the argument.
-/

namespace Erdos64.ClawFree
set_option maxHeartbeats 1500000

/-- All short factor lengths. -/
def factorLength (x : ℕ) : Prop := short x ∨ 17 ≤ x ∧ x ≤ 21

/-- The short contribution includes the outgoing edge. The second
number is the increase obtained by taking the other arc. -/
def turns (s d : ℕ) : Prop :=
  (s = 2 ∧ (d = 3 ∨ d = 7 ∨ d = 8 ∨ 17 ≤ d ∧ d ≤ 19)) ∨
  (s = 6 ∧ d = 7) ∨ (s = 5 ∧ d = 10)

theorem turn_bound (s d : ℕ) (h : turns s d) :
    2 ≤ s ∧ d ≤ 19 ∧ s + 7 ≤ 3*d := by
  unfold turns at h
  omega

private theorem possibilities {x : ℕ} (h : permitted x) (hlo : 3 ≤ x) (hhi : x ≤ 42) :
    factorLength x ∨ 33 ≤ x := by
  have h3 : 2*x ≤ 8 → 3*x < 8 := h 3
  have h4 : 2*x ≤ 16 → 3*x < 16 := h 4
  have h5 : 2*x ≤ 32 → 3*x < 32 := h 5
  have h6 : 2*x ≤ 64 → 3*x < 64 := h 6
  unfold factorLength short
  omega

/-- For at least three blocks the ratio exceeds 4/3. No chain of
steps of size at most 19 can end above 42 in a permitted interval. -/
theorem ring_cap (r : ℕ) (f : ℕ → ℕ) (ratio : 4*f 0 ≤ 3*f r)
    (step : ∀ i < r, f (i+1) ≤ f i + 19)
    (h : ∀ i ≤ r, permitted (f i)) : f r ≤ 42 := by
  by_contra! hlarge
  have hex : ∃ j : ℕ, f r < 2^j := ⟨_, Nat.lt_two_pow_self⟩
  let j := Nat.find hex
  have upper : f r < 2^j := Nat.find_spec hex
  have hj : 0 < j := by
    by_contra! hle
    rw [show j = 0 by omega, pow_zero] at upper
    omega
  let k := j-1
  have lower : ¬ f r < 2^k := Nat.find_min hex (show j-1 < j by omega)
  rw [show j = k.succ by unfold k; omega, Nat.pow_succ] at upper
  have cap := h r (le_refl r) (k+2)
  rw [pow_succ,pow_succ] at cap
  have h7 : 2*f r ≤ 128 → 3*f r < 128 := h r (le_refl r) 7
  have strong : 64 ≤ 2^k := by
    have hk : 6 ≤ k := by
      by_contra! hk
      have hsmall : 2^k ≤ 32 := Nat.pow_le_pow_right (by decide)
        (show k ≤ 5 by omega)
      omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have stays : ∀ i ≤ r, f i < 2^k := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have prev := ih (by omega)
      have hd := step i hi
      have hh := h i (by omega) (k+1)
      rw [pow_succ] at hh
      omega
  exact lower (stays r (le_refl r))

/-- The exceptional block contributes a and b. Its total is the
length of its rim plus two, and with one other block all four choices
would have to be permitted. -/
theorem two_blocks (a b s d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hl : factorLength (a+b-2)) (ht : turns s d)
    (h1 : permitted (a+s)) (h2 : permitted (a+s+d))
    (h3 : permitted (b+s)) (h4 : permitted (b+s+d)) : False := by
  have bound : 2 ≤ s ∧ s+d ≤ 21 ∧ b ≤ 21 := by
    unfold turns at ht
    unfold factorLength short at hl
    omega
  have A := possibilities h1 (by omega) (by omega)
  have B := possibilities h2 (by omega) (by omega)
  have C := possibilities h3 (by omega) (by omega)
  have D := possibilities h4 (by omega) (by omega)
  unfold factorLength short at hl A B C D
  unfold turns at ht
  omega

/-- Any two ordinary blocks force opposite kinds of increments.
Three such blocks are impossible. With just two, the two short
contributions are 2 each, leaving too much for the exceptional block. -/
theorem paired_turns (m s d t e : ℕ) (h : 3 ≤ m) (hm : m ≤ 31)
    (hmax : m+d+e ≤ 42) (hs : turns s d) (ht : turns t e)
    (h1 : permitted m) (h2 : permitted (m+d))
    (h3 : permitted (m+e)) (h4 : permitted (m+d+e)) :
    17 ≤ m ∧ s = 2 ∧ t = 2 ∧ (d = 3 ↔ e ≠ 3) := by
  have A := possibilities h1 h (by omega)
  have B := possibilities h2 (by omega) (by omega)
  have C := possibilities h3 (by omega) (by omega)
  have D := possibilities h4 (by omega) (by omega)
  unfold factorLength short at A B C D
  unfold turns at hs ht
  omega

#print axioms turn_bound
#print axioms ring_cap
#print axioms two_blocks
#print axioms paired_turns
end Erdos64.ClawFree
