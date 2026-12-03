import LapLongForkAction
import LapForkEigen

open Matrix Polynomial Module.End
namespace LapComplement

def longForkCubic (x : ℝ) : ℝ := x^3-6*x^2+8*x-2

def longForkFourth (x : ℝ) : ℝ := (2-x)*forkStem x-(x-1)
def longForkFifth (x : ℝ) : ℝ := (2-x)*longForkFourth x-forkStem x

def longForkVec (x : ℝ) : Fin 6 → ℝ :=
  ![x-1,-1,-1,forkStem x,longForkFourth x,longForkFifth x]

theorem long_fork_last_equation {x : ℝ} (z : longForkCubic x=0) :
    longForkFifth x-longForkFourth x=x*longForkFifth x := by
  unfold longForkFifth longForkFourth forkStem
  unfold longForkCubic at z
  linear_combination x*(x-3)*z

theorem long_fork_eigen_action {x : ℝ} (z : longForkCubic x=0) :
    (longFork.lapMatrix ℝ).mulVec (longForkVec x)=x • longForkVec x := by
  funext i
  rw [long_fork_lap_action]
  fin_cases i
  · change 3*(x-1)-(-1)-(-1)-forkStem x=x*(x-1)
    unfold forkStem
    ring
  · change (-1)-(x-1)=x*(-1)
    ring
  · change (-1)-(x-1)=x*(-1)
    ring
  · change 2*forkStem x-(x-1)-longForkFourth x=x*forkStem x
    unfold longForkFourth
    ring
  · change 2*longForkFourth x-forkStem x-longForkFifth x=x*longForkFourth x
    unfold longForkFifth
    ring
  · exact long_fork_last_equation z

theorem long_fork_eigen_of_cubic {x : ℝ} (z : longForkCubic x=0) :
    (longFork.lapMatrix ℝ).charpoly.IsRoot x := by
  let T : Module.End ℝ (Fin 6→ℝ) := (longFork.lapMatrix ℝ).toLin'
  have act := long_fork_eigen_action z
  have ne : longForkVec x ≠ 0 := by
    intro h
    have q := congrFun h (1:Fin 6)
    change (-1:ℝ)=0 at q
    linarith
  have eigen : T.HasEigenvector x (longForkVec x) := ⟨(mem_eigenspace_iff).mpr act,ne⟩
  have r := (hasEigenvalue_iff_isRoot_charpoly T _).mp (hasEigenvalue_of_hasEigenvector eigen)
  simpa only [T,Matrix.charpoly_toLin'] using r

#print axioms long_fork_eigen_of_cubic
end LapComplement
