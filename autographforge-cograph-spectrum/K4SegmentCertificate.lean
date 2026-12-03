import StraightSegmentSeparation

open SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

def k4X (i : Fin 4) : ℤ := ![0,6,0,2] i
def k4Y (i : Fin 4) : ℤ := ![0,0,6,2] i

def k4Point (i : Fin 4) : Plane := (k4X i,k4Y i)

def k4Det (a b c : Fin 4) : ℤ :=
  (k4X b-k4X a)*(k4Y c-k4Y a)-(k4Y b-k4Y a)*(k4X c-k4X a)

def k4Sep (a b c d : Fin 4) : Prop :=
  (0≤k4Det a b c ∧ 0≤k4Det a b d ∧ (0<k4Det a b c ∨ 0<k4Det a b d)) ∨
    (k4Det a b c≤0 ∧ k4Det a b d≤0 ∧ (k4Det a b c<0 ∨ k4Det a b d<0))

instance (a b c d : Fin 4) : Decidable (k4Sep a b c d) := by unfold k4Sep; infer_instance

private theorem k4_points_int_inj : ∀ i j : Fin 4, k4X i=k4X j → k4Y i=k4Y j → i=j := by
  decide +kernel

private theorem k4_det_int_ne : ∀ a b v : Fin 4,a≠b → v≠a → v≠b → k4Det a b v≠0 := by
  decide +kernel

private theorem k4_int_separated : ∀ a b c d : Fin 4,a≠b → c≠d →
    ((a=c ∧ b=d) ∨ (a=d ∧ b=c)) ∨ k4Sep a b c d ∨ k4Sep c d a b := by
  decide +kernel

theorem k4Point_injective : Function.Injective k4Point := by
  intro i j h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  change (k4X i:ℝ)=k4X j at x
  change (k4Y i:ℝ)=k4Y j at y
  exact k4_points_int_inj i j (by exact_mod_cast x) (by exact_mod_cast y)

theorem k4_det_cast (a b c : Fin 4) :
    lineDet (k4Point a) (k4Point b) (k4Point c)=(k4Det a b c:ℝ) := by
  unfold k4Point k4Det lineDet
  push_cast
  rfl

theorem k4Sep_sound {a b c d : Fin 4} (s : k4Sep a b c d) :
    weakSeparates (k4Point a) (k4Point b) (k4Point c) (k4Point d) := by
  unfold weakSeparates
  simp only [k4_det_cast]
  exact_mod_cast s

def completeFourLayout : SegmentLayout (⊤ : SimpleGraph (Fin 4)) where
  point := k4Point
  inj := k4Point_injective
  avoids := by
    intro a b e v s hs ht
    have ne : a≠b := e
    have np : k4Point a≠k4Point b := fun h=>ne (k4Point_injective h)
    by_cases h : v=a
    · subst v
      exact open_segment_ne_left np hs ht
    by_cases j : v=b
    · subst v
      exact open_segment_ne_right np hs ht
    intro eq
    have z := lineDet_on (k4Point a) (k4Point b) s
    rw [eq,k4_det_cast] at z
    exact k4_det_int_ne a b v ne h j (by exact_mod_cast z)
  apart := by
    intro a b c d e f s t hs ht hs' ht' eq
    rcases k4_int_separated a b c d e f with same|p|q
    · exact same
    · exact False.elim (weak_separation_no_cross (k4Sep_sound p) s t hs' ht' eq)
    · exact False.elim (weak_separation_no_cross (k4Sep_sound q) t s hs ht eq.symm)

#print axioms completeFourLayout
end LapComplement
