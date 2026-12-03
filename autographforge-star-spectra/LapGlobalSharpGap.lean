import LapConnectedSharpGap
import LapForkMaximum
import LapComponentRestriction
import LapSpectrumSubgraphBound

open SimpleGraph Matrix Polynomial Module.End
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sharp gap (4, forkEndpoint) holds without a connectivity assumption. Restrict
a largest-root eigenvector to a component where it is nonzero. -/
theorem lap_sharp_gap {s : ℝ} (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s)
    (gt : 4<s) : forkEndpoint≤s := by
  classical
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  have r0 : (G.lapMatrix ℝ).charpoly.IsRoot s := max.1
  have r : F.charpoly.IsRoot s := by
    simpa only [F,Matrix.charpoly_toLin'] using r0
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly F _).mpr r).exists_hasEigenvector
  have act : (G.lapMatrix ℝ).mulVec f=s • f := (mem_eigenspace_iff).mp hf
  have some : ∃ i,f i≠0 := by
    by_contra! p
    exact ne (funext p)
  obtain ⟨i,hi⟩ := some
  let C := G.connectedComponentMk i
  letI : Fintype C.supp := Fintype.ofFinite _
  let H := C.toSimpleGraph
  letI : DecidableRel H.Adj := Classical.decRel _
  let x : C.supp→ℝ := fun v=>f v
  have iC : i∈C.supp := rfl
  have zero : x≠0 := fun h=>hi (congrFun h ⟨i,iC⟩)
  have he : (H.lapMatrix ℝ).mulVec x=s • x := by
    funext j
    rw [show (H.lapMatrix ℝ).mulVec x j=(G.lapMatrix ℝ).mulVec f j from component_lap_action G C f j,act]
    rfl
  let T : Module.End ℝ (C.supp→ℝ) := (H.lapMatrix ℝ).toLin'
  have eigen : T.HasEigenvector s x := ⟨(mem_eigenspace_iff).mpr he,zero⟩
  have rH : (H.lapMatrix ℝ).charpoly.IsRoot s := by
    have q := (hasEigenvalue_iff_isRoot_charpoly T _).mp (hasEigenvalue_of_hasEigenvector eigen)
    simpa only [T,Matrix.charpoly_toLin'] using q
  let E : C.supp ↪ V := Function.Embedding.subtype (·∈C.supp)
  have upper (a : ℝ) (ha : (H.lapMatrix ℝ).charpoly.IsRoot a) : a≤s :=
    subgraph_root_le_bound H G E (fun _ _ h=>h) s (fun _ h=>max.2 h) _ ha
  exact connected_lap_sharp_gap H C.connected_toSimpleGraph ⟨rH,upper⟩ gt

/-- The gap is attained by the five-vertex fork; its right endpoint is
the least possible largest Laplacian root strictly greater than four. -/
theorem fork_attains_sharp_gap :
    4<forkEndpoint ∧
    IsGreatest {x : ℝ | (forkGraph.lapMatrix ℝ).charpoly.IsRoot x} forkEndpoint :=
  ⟨by linarith [forkEndpoint_spec.1],forkEndpoint_greatest⟩

#print axioms lap_sharp_gap
end LapComplement
