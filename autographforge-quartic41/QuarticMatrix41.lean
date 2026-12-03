import QuarticGraph41
import QuarticRows41

open Finset Matrix Polynomial SimpleGraph
namespace Quartic41
set_option linter.unusedSimpArgs false

def rowMatrix (n : Nat) : Matrix V V ℝ :=
  circulate (fun d=>(mass n d:ℝ))

theorem row_zero_eq : rowMatrix 0=1 := by
  rw [←circulate_delta]
  ext i j
  change (mass 0 (j-i):ℝ)=delta (j-i)
  rw [mass_zero]
  unfold delta
  split <;> norm_num

theorem row_one_eq : rowMatrix 1= (5:ℝ) • (1 : Matrix V V ℝ)+(graph.adjMatrix ℝ) := by
  ext i j
  rw [Matrix.add_apply,SimpleGraph.adjMatrix_apply]
  change ((mass 1 (j-i):ℤ):ℝ)=5*((1 : Matrix V V ℝ) i j)+(if j-i∈S then 1 else 0)
  rw [mass_one,Matrix.one_apply]
  by_cases e : i=j
  · subst j
    rw [sub_self]
    have no : (0:V)∉S := by decide
    simp [no]
  · have nz : j-i≠0 := sub_ne_zero.mpr (Ne.symm e)
    by_cases h : j-i∈S <;> simp [e,nz,h]

theorem row_mul_of_step {n : Nat}
    (h : ∀ i : V,convolve (mass 1) (mass n) i=mass (n+1) i) :
    rowMatrix 1*rowMatrix n=rowMatrix (n+1) := by
  unfold rowMatrix
  rw [circulate_mul]
  ext i j
  change (∑ k : V,(mass 1 k:ℝ)*(mass n ((j-i)-k):ℝ))=(mass (n+1) (j-i):ℝ)
  rw [←h]
  unfold convolve
  push_cast
  rfl

theorem row_shifted_action (x : V→ℝ) (a : ℝ)
    (act : (graph.adjMatrix ℝ).mulVec x=a • x) :
    (rowMatrix 1).mulVec x=(5+a) • x := by
  rw [row_one_eq,add_mulVec,smul_mulVec,one_mulVec,act,add_smul]

theorem row_step_action {n : Nat} {b : ℝ} {x : V→ℝ}
    (step : ∀ i : V,convolve (mass 1) (mass n) i=mass (n+1) i)
    (h1 : (rowMatrix 1).mulVec x=b • x)
    (hn : (rowMatrix n).mulVec x=b^n • x) :
    (rowMatrix (n+1)).mulVec x=b^(n+1) • x := by
  rw [←row_mul_of_step step,←mulVec_mulVec,hn,mulVec_smul,h1,smul_smul,pow_succ]

theorem row_zero_polynomial :
    -(rowMatrix 5)+ (34:ℝ) • rowMatrix 4- (405:ℝ) • rowMatrix 3+
      (2057:ℝ) • rowMatrix 2- (3886:ℝ) • rowMatrix 1+ (465:ℝ) • rowMatrix 0=0 := by
  ext i j
  have E := congrArg (fun x : ℤ=>(x:ℝ)) (annihilator (j-i))
  push_cast at E
  simpa only [rowMatrix,circulate,Matrix.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Nat.cast_ofNat,Matrix.zero_apply] using E

#print axioms row_zero_polynomial
end Quartic41
