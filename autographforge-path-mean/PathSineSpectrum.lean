import DoubleRomanPathRigidity
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Finset SimpleGraph Matrix
open scoped BigOperators
open private interior_neighbors first_neighbor last_neighbor from DoubleRomanPathRigidity

namespace PathSineSpectrum
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

noncomputable def theta (n : ℕ) (j : Fin n) : ℝ := ((j.val:ℝ)+1)*Real.pi/((n:ℝ)+1)
noncomputable def eigen (n : ℕ) (j : Fin n) : ℝ := 2*Real.cos (theta n j)
noncomputable def sine (n : ℕ) (j i : Fin n) : ℝ := Real.sin (((i.val:ℝ)+1)*theta n j)

theorem theta_pos (n : ℕ) (j : Fin n) : 0<theta n j := by
  unfold theta
  positivity

theorem theta_lt_pi (n : ℕ) (j : Fin n) : theta n j<Real.pi := by
  have lt : (j.val:ℝ)<n := by exact_mod_cast j.isLt
  have pp : (0:ℝ)<(n:ℝ)+1 := by positivity
  unfold theta
  apply (div_lt_iff₀ pp).mpr
  have f := mul_lt_mul_of_pos_right (show (j.val:ℝ)+1<(n:ℝ)+1 by linarith) Real.pi_pos
  simpa [mul_comm] using f

theorem theta_mono (n : ℕ) : StrictMono (theta n) := by
  intro i j lt
  have q : (i.val:ℝ)<j.val := by exact_mod_cast lt
  have d : (0:ℝ)<(n:ℝ)+1 := by positivity
  unfold theta
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) d

theorem eigen_anti (n : ℕ) : StrictAnti (eigen n) := by
  intro i j ij
  unfold eigen
  exact mul_lt_mul_of_pos_left
    (Real.strictAntiOn_cos
      ⟨(theta_pos n i).le,(theta_lt_pi n i).le⟩
      ⟨(theta_pos n j).le,(theta_lt_pi n j).le⟩ (theta_mono n ij)) (by norm_num)

theorem sine_nonzero {n : ℕ} (j : Fin n) : sine n j≠0 := by
  let i : Fin n := ⟨0,by have := j.isLt; omega⟩
  intro h
  have eq := congrFun h i
  have z : Real.sin (theta n j)=0 := by simpa [sine,i] using eq
  exact (Real.sin_pos_of_pos_of_lt_pi (theta_pos n j) (theta_lt_pi n j)).ne' z

private theorem end_sine {n : ℕ} (j : Fin n) :
    Real.sin (((n:ℝ)+1)*theta n j)=0 := by
  have d : (n:ℝ)+1≠0 := by positivity
  have eq : ((n:ℝ)+1)*theta n j=((j.val:ℝ)+1)*Real.pi := by
    unfold theta
    field_simp
  rw [eq,←Nat.cast_one,←Nat.cast_add,Real.sin_nat_mul_pi]

private theorem first_set {n : ℕ} (hn : 2≤n) :
    (pathGraph n).neighborFinset ⟨0,by omega⟩={⟨1,by omega⟩} := by
  ext u
  rw [mem_neighborFinset,mem_singleton]
  exact ⟨fun h=>first_neighbor hn u h.symm,fun h=>by rw [h]; exact pathGraph_adj.mpr (.inl rfl)⟩

private theorem last_set {n : ℕ} (hn : 2≤n) :
    (pathGraph n).neighborFinset ⟨n-1,by omega⟩={⟨n-2,by omega⟩} := by
  ext u
  rw [mem_neighborFinset,mem_singleton]
  refine ⟨fun h=>last_neighbor hn u h.symm,fun h=>?_⟩
  rw [h]
  exact pathGraph_adj.mpr (.inr (by change n-2+1=n-1; omega))

private theorem sum_neighbor_sine {n : ℕ} (hn : 2≤n) (j i : Fin n) :
    (∑ u∈(pathGraph n).neighborFinset i,sine n j u)=
      Real.sin ((i.val:ℝ)*theta n j)+Real.sin (((i.val:ℝ)+2)*theta n j) := by
  by_cases z : i.val=0
  · have hz : i=⟨0,by omega⟩ := Fin.ext z
    rw [hz,first_set hn,sum_singleton]
    norm_num [sine]
  by_cases last : i.val=n-1
  · have hz : i=⟨n-1,by omega⟩ := Fin.ext last
    rw [hz,last_set hn,sum_singleton]
    have a : ((n-2:ℕ):ℝ)+1=((n-1:ℕ):ℝ) := by exact_mod_cast (show n-2+1=n-1 by omega)
    have b : ((n-1:ℕ):ℝ)+2=(n:ℝ)+1 := by exact_mod_cast (show n-1+2=n+1 by omega)
    simp only [sine,Fin.val_mk,a,b,end_sine,add_zero]
  · have q : i.val+1<n := by have := i.isLt; omega
    have p : 0 < i.val := by omega
    rw [interior_neighbors p q,sum_pair]
    · have a : ((i.val-1:ℕ):ℝ)+1=(i.val:ℝ) := by exact_mod_cast (show i.val-1+1=i.val by omega)
      simp only [sine,Fin.val_mk,a,Nat.cast_add,Nat.cast_one]
      ring_nf
    · intro e
      have f := congrArg Fin.val e
      change i.val-1=i.val+1 at f
      omega

theorem action {n : ℕ} (hn : 2≤n) (j : Fin n) :
    ((pathGraph n).adjMatrix ℝ).mulVec (sine n j)=eigen n j • sine n j := by
  funext i
  rw [adjMatrix_mulVec_apply,sum_neighbor_sine hn j i]
  change Real.sin ((i.val:ℝ)*theta n j)+Real.sin (((i.val:ℝ)+2)*theta n j)=
    2*Real.cos (theta n j)*Real.sin (((i.val:ℝ)+1)*theta n j)
  have a : (i.val:ℝ)*theta n j=((i.val:ℝ)+1)*theta n j-theta n j := by ring
  have b : ((i.val:ℝ)+2)*theta n j=((i.val:ℝ)+1)*theta n j+theta n j := by ring
  nth_rw 1 [a]
  rw [b,Real.sin_sub,Real.sin_add]
  ring

theorem charpoly {n : ℕ} (hn : 2≤n) :
    ((pathGraph n).adjMatrix ℝ).charpoly=∏ j : Fin n,(Polynomial.X-Polynomial.C (eigen n j)) := by
  classical
  let A := (pathGraph n).adjMatrix ℝ
  let F : Module.End ℝ (Fin n→ℝ) := A.toLin'
  have ev (j : Fin n) : F (sine n j)=eigen n j • sine n j := action hn j
  have he (j : Fin n) : F.HasEigenvector (eigen n j) (sine n j) :=
    ⟨(Module.End.mem_eigenspace_iff).mpr (ev j),sine_nonzero j⟩
  have ind := F.eigenvectors_linearIndependent' (eigen n) (eigen_anti n).injective (sine n) he
  let B := basisOfLinearIndependentOfCardEqFinrank' (sine n) ind (by simp)
  have vec (j : Fin n) : B j=sine n j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (sine n) ind (by simp)) j
  have mat : LinearMap.toMatrix B B F=Matrix.diagonal (eigen n) := by
    ext i j
    rw [LinearMap.toMatrix_apply,vec,ev,←vec]
    simp [Matrix.diagonal_apply,eq_comm]
    by_cases e : i=j <;> simp [Finsupp.single_apply,e,eq_comm]
  rw [←Matrix.charpoly_toLin' A,←LinearMap.charpoly_toMatrix F B,mat,Matrix.charpoly_diagonal]

#print axioms charpoly
end PathSineSpectrum
