import LapLongForkEigen

namespace LapComplement

theorem long_fork_scalar_elimination (x c a b d e f : ℝ)
    (q0 : (3-x)*c-a-b-d=0)
    (q1 : (1-x)*a-c=0) (q2 : (1-x)*b-c=0)
    (q3 : (2-x)*d-c-e=0) (q4 : (2-x)*e-d-f=0)
    (q5 : (1-x)*f-e=0) :
    -(x*(x-3)*longForkCubic x*f)=0 := by
  let k := (1-x)*(3-x)-2
  let j := k*(2-x)-(1-x)
  let p := j*(2-x)-k
  have zz : (1-x)*((3-x)*c-a-b-d)+((1-x)*a-c)+((1-x)*b-c)+
      k*((2-x)*d-c-e)+j*((2-x)*e-d-f)+p*((1-x)*f-e)=0 := by
    simp only [q0,q1,q2,q3,q4,q5,mul_zero,add_zero]
  dsimp only [k,j,p] at zz
  unfold longForkCubic
  linear_combination zz

end LapComplement
