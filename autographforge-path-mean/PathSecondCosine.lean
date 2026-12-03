import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace PathSecondCosine
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

noncomputable def second (n : ℕ) : ℝ := 2*Real.cos (2*Real.pi/((n:ℝ)+1))

private theorem sinc (a x : ℝ) :
    Real.sin (x+a)-Real.sin (x-a)=Real.sin a*(2*Real.cos x) := by
  rw [Real.sin_add,Real.sin_sub]
  ring

theorem second_four : second 4≤3/4 := by
  let t := Real.pi/5
  let x := 2*Real.cos (2*t)
  have p : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; positivity)
    (by dsimp [t]; linarith [Real.pi_pos])
  have a := sinc t (2*t)
  have b := sinc t (4*t)
  rw [show 2*t+t=3*t by ring,show 2*t-t=t by ring] at a
  rw [show 4*t+t=Real.pi by dsimp [t]; ring,show 4*t-t=3*t by ring,Real.sin_pi] at b
  have z : Real.sin t*(1+x+2*Real.cos (4*t))=0 := by dsimp [x]; nlinarith
  have eq := (mul_eq_zero.mp z).resolve_left p.ne'
  have dc : 2*Real.cos (4*t)=x^2-2 := by
    have eq := Real.cos_two_mul (2*t)
    change Real.cos (2*(2*t))=_ at eq
    rw [show 4*t=2*(2*t) by ring,eq]
    dsimp [x]
    ring
  rw [dc] at eq
  have q : x≤3/4 := by
    by_contra! h
    let z := x-3/4
    have zp : 0<z := by dsimp [z]; linarith
    have xx : x=z+3/4 := by dsimp [z]; ring
    rw [xx] at eq
    nlinarith [sq_nonneg z]
  unfold second
  norm_num
  rw [show 2*Real.pi/5=2*t by dsimp [t]; ring]
  exact q

theorem second_six : second 6≤5/4 := by
  let t := Real.pi/7
  let x := 2*Real.cos (2*t)
  have p : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; positivity)
    (by dsimp [t]; linarith [Real.pi_pos])
  have a := sinc t (2*t)
  have b := sinc t (4*t)
  have c := sinc t (6*t)
  rw [show 2*t+t=3*t by ring,show 2*t-t=t by ring] at a
  rw [show 4*t+t=5*t by ring,show 4*t-t=3*t by ring] at b
  rw [show 6*t+t=Real.pi by dsimp [t]; ring,show 6*t-t=5*t by ring,Real.sin_pi] at c
  have z : Real.sin t*(1+x+2*Real.cos (4*t)+2*Real.cos (6*t))=0 := by dsimp [x]; nlinarith
  have eq := (mul_eq_zero.mp z).resolve_left p.ne'
  have q2 : 2*Real.cos (4*t)=x^2-2 := by
    rw [show 4*t=2*(2*t) by ring,Real.cos_two_mul]
    dsimp [x]
    ring
  have q3 : 2*Real.cos (6*t)=x^3-3*x := by
    rw [show 6*t=3*(2*t) by ring,Real.cos_three_mul]
    dsimp [x]
    ring
  rw [q2,q3] at eq
  have q : x≤5/4 := by
    by_contra! h
    let z := x-5/4
    have zp : 0<z := by dsimp [z]; linarith
    have xx : x=z+5/4 := by dsimp [z]; ring
    rw [xx] at eq
    have z3 : 0≤z^3 := pow_nonneg zp.le _
    nlinarith [sq_nonneg z]
  unfold second
  norm_num
  rw [show 2*Real.pi/7=2*t by dsimp [t]; ring]
  exact q

theorem cosine_comparison (n : ℕ) (hn : 2≤n) {a : ℝ} (ap : 0≤a)
    (ai : a≤2*Real.pi/((n:ℝ)+1)) : second n≤2*Real.cos a := by
  have dp : (0:ℝ)<(n:ℝ)+1 := by positivity
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have angle : 2*Real.pi/((n:ℝ)+1)≤Real.pi :=
    (div_le_iff₀ dp).mpr (by nlinarith [Real.pi_pos])
  exact mul_le_mul_of_nonneg_left
    (Real.strictAntiOn_cos.antitoneOn ⟨ap,ai.trans angle⟩ ⟨ap.trans ai,angle⟩ ai) (by norm_num)

theorem cap_zero (n : ℕ) (hn : 2≤n) (h : n≤3) : second n≤0 := by
  have nr : (n:ℝ)≤3 := by exact_mod_cast h
  have c := cosine_comparison n hn (a:=Real.pi/2) (by positivity)
    ((le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by nlinarith [Real.pi_pos]))
  simpa [Real.cos_pi_div_two] using c

theorem cap_one (n : ℕ) (hn : 2≤n) (h : n≤5) : second n≤1 := by
  have nr : (n:ℝ)≤5 := by exact_mod_cast h
  have c := cosine_comparison n hn (a:=Real.pi/3) (by positivity)
    ((le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by nlinarith [Real.pi_pos]))
  rw [Real.cos_pi_div_three] at c
  linarith

theorem cap_three_halves (n : ℕ) (hn : 2≤n) (h : n≤7) : second n≤3/2 := by
  have nr : (n:ℝ)≤7 := by exact_mod_cast h
  have c := cosine_comparison n hn (a:=Real.pi/4) (by positivity)
    ((le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by nlinarith [Real.pi_pos]))
  rw [Real.cos_pi_div_four] at c
  have s : Real.sqrt 2≤3/2 := by
    by_contra! gt
    have s := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    nlinarith
  linarith

theorem cap_seven_quarters (n : ℕ) (hn : 2≤n) (h : n≤11) : second n≤7/4 := by
  have nr : (n:ℝ)≤11 := by exact_mod_cast h
  have c := cosine_comparison n hn (a:=Real.pi/6) (by positivity)
    ((le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by nlinarith [Real.pi_pos]))
  rw [Real.cos_pi_div_six] at c
  have s : Real.sqrt 3≤7/4 := by
    by_contra! gt
    have s := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    nlinarith
  linarith

theorem cap_two (n : ℕ) : second n≤2 := by
  unfold second
  linarith [Real.cos_le_one (2*Real.pi/((n:ℝ)+1))]

theorem matching_bound (n : ℕ) (hn : 2≤n) : second n≤(((n/2:ℕ):ℝ))/2 := by
  by_cases big : 8≤n
  · have q : (4:ℝ)≤(n/2:ℕ) := by exact_mod_cast (show 4≤n/2 by omega)
    linarith [cap_two n]
  · interval_cases n
    · exact (cap_zero 2 (by decide) (by decide)).trans (by norm_num)
    · exact (cap_zero 3 (by decide) (by decide)).trans (by norm_num)
    · simpa using cap_one 4 (by decide) (by decide)
    · simpa using cap_one 5 (by decide) (by decide)
    · simpa using cap_three_halves 6 (by decide) (by decide)
    · simpa using cap_three_halves 7 (by decide) (by decide)

theorem triameter_bound (n : ℕ) (hn : 3≤n) : second n≤((n:ℝ)-1)/4 := by
  by_cases big : 9≤n
  · have q : (9:ℝ)≤n := by exact_mod_cast big
    linarith [cap_two n]
  · interval_cases n
    · exact (cap_zero 3 (by decide) (by decide)).trans (by norm_num)
    · exact second_four.trans (by norm_num)
    · exact (cap_one 5 (by decide) (by decide)).trans (by norm_num)
    · exact second_six.trans (by norm_num)
    · exact (cap_three_halves 7 (by decide) (by decide)).trans (by norm_num)
    · exact (cap_seven_quarters 8 (by decide) (by decide)).trans (by norm_num)

#print axioms matching_bound
#print axioms triameter_bound
end PathSecondCosine
