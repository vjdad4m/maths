import LapComponentRestriction
import LapSpectrumSubgraphBound

open SimpleGraph Matrix Polynomial Finset Module.End
namespace LapComplement
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel C.toSimpleGraph.Adj]

theorem component_zero_extension_action {a : ℝ} (f : C.supp→ℝ)
    (act : (C.toSimpleGraph.lapMatrix ℝ).mulVec f=a • f) :
    ∃ y : V→ℝ,(∀ (i : C.supp), y i=f i) ∧ (G.lapMatrix ℝ).mulVec y=a • y := by
  classical
  let y : V→ℝ := fun i=>if h : i∈C.supp then f ⟨i,h⟩ else 0
  have inside (i : C.supp) : y i=f i := by
    exact dif_pos i.property
  refine ⟨y,inside,?_⟩
  have restrict : (fun i : C.supp=>y i)=f := funext inside
  funext i
  by_cases hi : i∈C.supp
  · have eq := component_lap_action G C y ⟨i,hi⟩
    rw [restrict,act] at eq
    exact eq.symm.trans (congrArg (fun z : ℝ=>a*z) (inside ⟨i,hi⟩).symm)
  · have yi : y i=0 := dif_neg hi
    have ne (j : V) (hj : j∈G.neighborFinset i) : y j=0 := by
      apply dif_neg
      intro jc
      exact hi (C.mem_supp_of_adj_mem_supp jc ((G.mem_neighborFinset i j).mp hj).symm)
    have ss : ∑ j∈G.neighborFinset i,y j=0 := sum_eq_zero ne
    rw [lapMatrix_mulVec_apply,yi,ss]
    change (G.degree i:ℝ)*0-0=a*y i
    rw [yi,mul_zero,mul_zero,sub_zero]

theorem component_root_is_host_root (a : ℝ)
    (r : (C.toSimpleGraph.lapMatrix ℝ).charpoly.IsRoot a) :
    (G.lapMatrix ℝ).charpoly.IsRoot a := by
  let T : Module.End ℝ (C.supp→ℝ) := (C.toSimpleGraph.lapMatrix ℝ).toLin'
  have r' : T.charpoly.IsRoot a := by simpa only [T,Matrix.charpoly_toLin'] using r
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly T _).mpr r').exists_hasEigenvector
  obtain ⟨y,incl,act⟩ := component_zero_extension_action G C f (mem_eigenspace_iff.mp hf)
  have yn : y≠0 := by
    intro b
    apply ne
    funext j
    exact (incl j).symm.trans (congrFun b (j:V))
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  have eig : F.HasEigenvector a y := ⟨(mem_eigenspace_iff).mpr act,yn⟩
  have q := (hasEigenvalue_iff_isRoot_charpoly F _).mp (hasEigenvalue_of_hasEigenvector eig)
  simpa only [F,Matrix.charpoly_toLin'] using q

#print axioms component_root_is_host_root
end LapComplement
