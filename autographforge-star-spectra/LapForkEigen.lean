import LapForkAction
import LapSpectrumSubgraphBound

open Matrix Polynomial Module.End
namespace LapComplement

def forkCubic (x : ℝ) : ℝ := x^3 - 7*x^2 + 13*x-5

def forkStem (x : ℝ) : ℝ := (3-x)*(x-1)+2
def forkTip (x : ℝ) : ℝ := (2-x)*forkStem x-(x-1)

theorem fork_tip_eq {x : ℝ} (z : forkCubic x=0) :
    forkTip x-forkStem x=x*forkTip x := by
  unfold forkTip forkStem
  unfold forkCubic at z
  linear_combination -x*z

def forkEigenVec (x : ℝ) : Fin 5 → ℝ :=
  ![x-1,-1,-1,forkStem x,forkTip x]

theorem fork_eigen_action {x : ℝ} (z : forkCubic x=0) :
    (forkGraph.lapMatrix ℝ).mulVec (forkEigenVec x)=x • forkEigenVec x := by
  funext i
  rw [fork_lap_action]
  fin_cases i
  · change 3*(x-1)-(-1)-(-1)-forkStem x=x*(x-1)
    unfold forkStem
    ring
  · change (-1)-(x-1)=x*(-1)
    ring
  · change (-1)-(x-1)=x*(-1)
    ring
  · change 2*forkStem x-(x-1)-forkTip x=x*forkStem x
    unfold forkTip
    ring
  · exact fork_tip_eq z
theorem fork_eigen_of_cubic {x : ℝ} (z : forkCubic x=0) :
    (forkGraph.lapMatrix ℝ).charpoly.IsRoot x := by
  let T : Module.End ℝ (Fin 5→ℝ) := (forkGraph.lapMatrix ℝ).toLin'
  have act := fork_eigen_action z
  have ne : forkEigenVec x ≠ 0 := by
    intro h
    have q := congrFun h (1:Fin 5)
    change (-1:ℝ)=0 at q
    linarith
  have eigen : T.HasEigenvector x (forkEigenVec x) := ⟨(mem_eigenspace_iff).mpr act,ne⟩
  have r := (hasEigenvalue_iff_isRoot_charpoly T _).mp (hasEigenvalue_of_hasEigenvector eigen)
  simpa only [T,Matrix.charpoly_toLin'] using r

#print axioms fork_eigen_of_cubic
end LapComplement
