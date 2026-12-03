import HoffmanSingletonSpectralBound

open Finset Matrix Polynomial SimpleGraph
namespace HoffmanSingleton
open LapComplement
set_option linter.unusedSimpArgs false

def probe : Vertex→ℝ := (fun i=>if i=0 then (1:ℝ) else 0) - (fun i=>if i=1 then 1 else 0)

theorem probe_sum : ∑ i,probe i=0 := by
  simp [probe,Pi.sub_apply,Finset.sum_sub_distrib]

theorem probe_adj0 : (graph.adjMatrix ℝ).mulVec probe 0= -1 := by
  rw [adjMatrix_mulVec_apply]
  have no : (0 : Vertex)∉graph.neighborFinset 0 := by
    rw [graph.mem_neighborFinset]
    change edge 0 0≠true
    decide
  have yes : (1 : Vertex)∈graph.neighborFinset 0 := by
    rw [graph.mem_neighborFinset]
    change edge 0 1=true
    decide
  simp [probe,Pi.sub_apply,Finset.sum_sub_distrib,no,yes]

theorem hof_bottom_root (checks : ∀ u v,common u v=expected u v) :
    (graph.adjMatrix ℝ).charpoly.IsRoot (-3) := by
  let A := graph.adjMatrix ℝ
  let z : Vertex→ℝ := A.mulVec probe-(2:ℝ) • probe
  have poly := hof_moore_matrix checks
  change A*A+A=(6:ℝ) • (1 : Matrix Vertex Vertex ℝ)+ones at poly
  have con := congrArg (fun M : Matrix Vertex Vertex ℝ=>M.mulVec probe) poly
  change (A*A+A).mulVec probe=((6:ℝ) • (1 : Matrix Vertex Vertex ℝ)+ones).mulVec probe at con
  rw [add_mulVec,←mulVec_mulVec,add_mulVec,smul_mulVec,one_mulVec,
    ones_mulVec_zero probe probe_sum,add_zero] at con
  refine (root_iff_nonzero_vector A (-3)).mpr ⟨z,?_,?_⟩
  · change A.mulVec (A.mulVec probe-(2:ℝ) • probe)=(-3) • (A.mulVec probe-(2:ℝ) • probe)
    rw [mulVec_sub,mulVec_smul]
    funext i
    have q := congrFun con i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at q ⊢
    linear_combination q
  · intro h
    have eq := congrFun h (0 : Vertex)
    change (A.mulVec probe 0)-(2:ℝ)*probe 0=0 at eq
    rw [show A.mulVec probe 0= -1 from probe_adj0] at eq
    norm_num [probe,Pi.sub_apply] at eq

theorem hof_lap_exact (checks : ∀ u v,common u v=expected u v) :
    IsGreatest {s : ℝ | (graph.lapMatrix ℝ).charpoly.IsRoot s} 10 := by
  refine ⟨(hof_lap_root_shift checks 10).mpr ?_, fun s h=>hof_lap_upper checks s h⟩
  have e : (7:ℝ)-10 = -3 := by norm_num
  rw [e]
  exact hof_bottom_root checks

#print axioms hof_lap_exact
end HoffmanSingleton
