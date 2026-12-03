import LapOrderBound

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]

/-- A complete cross join on two nonempty sides has Laplacian maximum
eigenvalue equal to the graph order. -/
theorem greatest_join (A : Finset V) (pa : A.Nonempty) (pb : ((univ : Finset V)\A).Nonempty)
    (join : ∀ i∈A, ∀ j∉A, G.Adj i j) :
    IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} (Fintype.card V:ℝ) := by
  classical
  let B := (univ : Finset V)\A
  let f : V→ℝ := fun i=>if i∈A then (B.card:ℝ) else -(A.card:ℝ)
  have eqA : univ.filter (·∈A)=A := by ext i; simp
  have eqB : univ.filter (·∉A)=B := by ext i; simp [B]
  have zero : ∑ i,f i=0 := by
    simp only [f,sum_ite,eqA,eqB,sum_const,nsmul_eq_mul]
    ring
  have ker : (Gᶜ.lapMatrix ℝ).mulVec f=0 := by
    apply (lapMatrix_mulVec_eq_zero_iff_forall_adj Gᶜ).mpr
    intro i j h
    have hG := (compl_adj _ _ _).mp h
    by_cases ei : i∈A <;> by_cases ej : j∈A
    · simp [f,ei,ej]
    · exact (hG.2 (join i ei j ej)).elim
    · exact (hG.2 (join j ej i ei).symm).elim
    · simp [f,ei,ej]
  have fne : f≠0 := by
    obtain ⟨i,hi⟩ := pa
    intro h
    have v := congrFun h i
    have n : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr pb
    exact n.ne' (by simpa [f,hi] using v)
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  have ef : F.HasEigenvector (Fintype.card V:ℝ) f :=
    ⟨(mem_eigenspace_iff).mpr (action f zero ker),fne⟩
  constructor
  · have r := (hasEigenvalue_iff_isRoot_charpoly F _).mp (hasEigenvalue_of_hasEigenvector ef)
    change (G.lapMatrix ℝ).charpoly.IsRoot (Fintype.card V:ℝ)
    simpa only [F,Matrix.charpoly_toLin'] using r
  · intro a h
    exact root_le_order G h

#print axioms greatest_join
end LapComplement
