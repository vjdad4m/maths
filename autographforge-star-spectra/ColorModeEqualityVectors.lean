import ColorModeEqualityRegular

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem coloring_equality_modes_top {k : ℕ} (c : G.Coloring (Fin k)) (kn : 1<k)
    (x : V→ℝ) (a s : ℝ) (act : (G.adjMatrix ℝ).mulVec x=a • x)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s)
    (eq : (k:ℝ)*a=((k:ℝ)-1)*s) (i : Fin k) :
    (G.lapMatrix ℝ).mulVec (colorVector c x i)=s • (colorVector c x i) := by
  let f := colorVector c x
  let gap (i : Fin k) :=
    s*(f i ⬝ᵥ f i)-f i ⬝ᵥ ((G.lapMatrix ℝ).mulVec (f i))
  have gn (i : Fin k) : 0≤gap i := sub_nonneg.mpr (rayleigh_bound _ s
    (G.isHermitian_lapMatrix (R:=ℝ)) ub (f i))
  have en := coloring_equality_lap_energy_zero G c kn x a s act ub eq
  rw [SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,act,dotProduct_smul] at en
  have E : x ⬝ᵥ ((G.degMatrix ℝ).mulVec x)=a*(x ⬝ᵥ x) := sub_eq_zero.mp en
  have z : (∑ i,gap i)=0 := by
    simp only [gap, f, sum_sub_distrib,←Finset.mul_sum,colorVector_norm_sum,SimpleGraph.lapMatrix,
      sub_mulVec,dotProduct_sub,colorVector_degree_sum,colorVector_adjacency_sum,E,act,dotProduct_smul,
      smul_eq_mul]
    linear_combination -(k:ℝ)*(x ⬝ᵥ x)*eq
  have zi : gap i=0 := (sum_eq_zero_iff_of_nonneg (fun i _=>gn i)).mp z i (mem_univ i)
  apply rayleigh_attains_upper _ _ (G.isHermitian_lapMatrix (R:=ℝ)) ub (f i)
  exact (sub_eq_zero.mp zi).symm

#print axioms coloring_equality_modes_top
end LapComplement
