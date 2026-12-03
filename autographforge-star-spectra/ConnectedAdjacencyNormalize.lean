import ConnectedAdjacencyPositiveMode

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem positive_mode_positive_root {x : V→ℝ} {a : ℝ} (xp : ∀ i,0<x i)
    (act : (G.adjMatrix ℝ).mulVec x=a • x) {i j : V} (ij : G.Adj i j) :
    0<a := by
  have h := congrFun act i
  change (G.adjMatrix ℝ).mulVec x i=a*x i at h
  rw [adjMatrix_mulVec_apply] at h
  have ps : 0<∑ v∈G.neighborFinset i,x v :=
    Finset.sum_pos' (fun v _=>(xp v).le) ⟨j,(G.mem_neighborFinset i j).mpr ij,xp j⟩
  rw [h] at ps
  exact pos_of_mul_pos_left ps (xp i).le

theorem normalize_positive_eigenmode [Nonempty V] (A : Matrix V V ℝ) (x : V→ℝ) (a : ℝ)
    (xp : ∀ i,0<x i) (act : A.mulVec x=a • x) :
    ∃ y : V→ℝ, (∀ i,0<y i) ∧ y ⬝ᵥ y=1 ∧ A.mulVec y=a • y := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have nx : x≠0 := by
    intro h
    exact (xp i).ne' (congrFun h i)
  let n := Real.sqrt (x ⬝ᵥ x)
  have np : 0<n := Real.sqrt_pos.2 (dot_self_pos_of_ne nx)
  let y := n⁻¹ • x
  refine ⟨y,?_,?_,?_⟩
  · intro j
    exact mul_pos (inv_pos.mpr np) (xp j)
  · change (n⁻¹ • x) ⬝ᵥ (n⁻¹ • x)=1
    rw [smul_dotProduct,dotProduct_smul]
    change n⁻¹*(n⁻¹*(x ⬝ᵥ x))=1
    have eq : n^2=x ⬝ᵥ x := Real.sq_sqrt (dot_self_pos_of_ne nx).le
    rw [←eq]
    field_simp [np.ne']
  · change A.mulVec (n⁻¹ • x)=a • (n⁻¹ • x)
    rw [mulVec_smul,act,smul_comm n⁻¹ a x]

theorem connected_normalized_radius_mode (con : G.Connected) {i j : V} (ij : G.Adj i j) :
    ∃ a : ℝ, IsGreatest {r : ℝ | (G.adjMatrix ℝ).charpoly.IsRoot r} a ∧
      0<a ∧ ∃ x : V→ℝ, (∀ i,0<x i) ∧ x ⬝ᵥ x=1 ∧ (G.adjMatrix ℝ).mulVec x=a • x := by
  let : Nonempty V := con.nonempty
  obtain ⟨a,ma⟩ := real_symmetric_greatest_root (G.adjMatrix ℝ) (G.isHermitian_adjMatrix (R:=ℝ))
  obtain ⟨x,xp,hx⟩ := connected_positive_mode_at_radius G con a ma
  exact ⟨a,ma,positive_mode_positive_root G xp hx ij,normalize_positive_eigenmode _ x a xp hx⟩

#print axioms connected_normalized_radius_mode
end LapComplement
