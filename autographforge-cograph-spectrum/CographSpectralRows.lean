import CographSpectralMean

open Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cograph_mean_scalar (n : ℕ) (n2 : 2≤n) :
    3*(2-2/(n:ℝ))-1≤n := by
  by_cases e : n=2
  · rw [e]
    norm_num
  · have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have n3 : (3:ℝ)≤n := by exact_mod_cast (show 3≤n by omega)
    have m := mul_nonneg (show 0<(n:ℝ)-2 by linarith).le (sub_nonneg.mpr n3)
    apply le_of_mul_le_mul_right _ np
    have div : (2/(n:ℝ))*(n:ℝ)=2 := div_mul_cancel₀ _ np.ne'
    nlinarith only [m,div]

/-- Physical catalogue row 5013 for connected graphs on at least two vertices. -/
theorem row5013 (n2 : 2≤Fintype.card V) (con : G.Connected)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a < 3*meanDistance G-1) :
    ¬IsCograph G := by
  intro cog
  have b := bound _ (connected_cograph_top G n2 con cog).1
  have m := connected_cograph_mean_bound G n2 con cog
  have s := cograph_mean_scalar (Fintype.card V) n2
  linarith only [b,m,s]

#print axioms row5013
end CographSpectrum
