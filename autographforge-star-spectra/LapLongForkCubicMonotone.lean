import LapLongForkEigen

open Set
namespace LapComplement

theorem longForkCubic_shift (u : ℝ) :
    longForkCubic (4+u)=u^3+6*u^2+8*u-2 := by unfold longForkCubic; ring

theorem longForkCubic_mono : StrictMonoOn longForkCubic (Ici 4) := by
  intro x hx y hy xy
  have a : 0≤x-4 := sub_nonneg.mpr hx
  have b : 0≤y-4 := sub_nonneg.mpr hy
  have ab : x-4≤y-4 := by linarith
  have q2 := pow_le_pow_left₀ a ab 2
  have q3 := pow_le_pow_left₀ a ab 3
  calc
    longForkCubic x = (x-4)^3+6*(x-4)^2+8*(x-4)-2 := by
      conv_lhs => rw [show x=4+(x-4) by ring, longForkCubic_shift]
    _ < (y-4)^3+6*(y-4)^2+8*(y-4)-2 := by linarith
    _ = longForkCubic y := by
      conv_rhs => rw [show y=4+(y-4) by ring, longForkCubic_shift]

#print axioms longForkCubic_mono
end LapComplement
