import LapMaxDegree

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_root_at_least_degree_succ (c : V) (positive : 0<G.degree c) :
    ∃ a : ℝ, (G.lapMatrix ℝ).charpoly.IsRoot a ∧ (G.degree c:ℝ)+1≤a := by
  classical
  let _ : Nonempty V := ⟨c⟩
  let P := (G.lapMatrix ℝ).charpoly
  have pn : P≠0 := (Matrix.charpoly_monic _).ne_zero
  have rz : P.IsRoot 0 := by
    change (G.lapMatrix ℝ).charpoly.eval 0=0
    rw [Matrix.eval_charpoly]
    have iz : Matrix.scalar V (0:ℝ)=0 := by
      ext i j
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply,ite_self,Matrix.zero_apply]
    rw [iz,zero_sub,Matrix.det_neg,G.det_lapMatrix_eq_zero,mul_zero]
  let R := P.roots.toFinset
  have rr (a : ℝ) : a∈R ↔ P.IsRoot a :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots pn)
  have ex : R.Nonempty := ⟨0,(rr 0).mpr rz⟩
  refine ⟨R.max' ex,(rr _).mp (Finset.max'_mem _ _),?_⟩
  exact degree_succ_le_lap_bound G c positive _ (fun a h=>Finset.le_max' _ a ((rr a).mpr h))

theorem degree_le_two_of_lap_lt_four
    (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) (c : V) :
    G.degree c≤2 := by
  by_contra! e
  have pos : 0<G.degree c := by omega
  obtain ⟨a,ha,le⟩ := exists_root_at_least_degree_succ G c pos
  have t : (3:ℝ)≤G.degree c := by exact_mod_cast (show 3≤G.degree c by omega)
  linarith [h a ha]

#print axioms exists_root_at_least_degree_succ
#print axioms degree_le_two_of_lap_lt_four
end LapComplement
