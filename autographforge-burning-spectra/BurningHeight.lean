import BurningSlater

namespace BurningHeight
open SimpleGraph BurningSlater

variable {V : Type*} (G : SimpleGraph V)

theorem walk_height (h : V → ℕ)
    (step : ∀ {u v}, G.Adj u v → h u ≤ h v + 1 ∧ h v ≤ h u + 1)
    {u v} (p : G.Walk u v) : h u ≤ h v + p.length ∧ h v ≤ h u + p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    have := step e
    simp only [Walk.length_cons]
    omega

noncomputable def burningNumber (G : SimpleGraph V) : ℕ := sInf {k | BurnsIn G k}

theorem burning_attained [Fintype V] : BurnsIn G (burningNumber G) := by
  apply Nat.sInf_mem (s := {b | BurnsIn G b})
  let e := Fintype.equivFin V
  refine ⟨_, e.symm, ?_⟩
  intro v
  refine ⟨e v, ?_⟩
  rw [e.symm_apply_apply, dist_self]
  exact Nat.zero_le _

/-- A connected graph with a height changing by at most one on edges
requires more than b rounds if it has b+1 sufficiently spaced heights. -/
theorem burning_gt_of_height [Fintype V] (conn : G.Connected) (h : V → ℕ)
    (step : ∀ {u v}, G.Adj u v → h u ≤ h v+1 ∧ h v ≤ h u+1)
    (b : ℕ) (point : Fin (b+1) → V) (hp : ∀ i, h (point i) = i.val*(2*b+1)) :
    b < burningNumber G := by
  by_contra! hle
  obtain ⟨s,hs⟩ := burning_attained G
  choose f hf using fun i : Fin (b+1) => hs (point i)
  have hinj : Function.Injective f := by
    intro i j eq
    have hc₁ := hf i
    have hc₂ := hf j
    obtain ⟨p,hp₁⟩ := conn.exists_walk_length_eq_dist (point i) (s (f i))
    obtain ⟨q,hp₂⟩ := conn.exists_walk_length_eq_dist (point j) (s (f j))
    have hi := walk_height G h step p
    have hj := walk_height G h step q
    rw [hp i, hp₁, eq] at hi
    rw [hp j, hp₂] at hj
    rw [eq] at hc₁
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hstep := Nat.mul_le_mul_right (2*b+1) (show i.val+1 ≤ j.val by omega)
      rw [Nat.add_mul, one_mul] at hstep
      omega
    · have hstep := Nat.mul_le_mul_right (2*b+1) (show j.val+1 ≤ i.val by omega)
      rw [Nat.add_mul, one_mul] at hstep
      omega
  have hn := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hn
  omega

#print axioms burning_gt_of_height
end BurningHeight
