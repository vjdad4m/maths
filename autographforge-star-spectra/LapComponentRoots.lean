import LapComponentExtension

open SimpleGraph Matrix Polynomial Module.End
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Use canonical finite and adjacency instances to refer to the
characteristic polynomial of an unlabeled connected component. -/
noncomputable def componentLapCharpoly (C : G.ConnectedComponent) : ℝ[X] := by
  classical
  letI : Fintype C.supp := Fintype.ofFinite _
  exact (C.toSimpleGraph.lapMatrix ℝ).charpoly

theorem host_root_is_component_root {s : ℝ} (r0 : (G.lapMatrix ℝ).charpoly.IsRoot s) :
    ∃ C : G.ConnectedComponent,(componentLapCharpoly G C).IsRoot s := by
  classical
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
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
  exact ⟨C,rH⟩

theorem componentLapCharpoly_root_iff {a : ℝ} :
    (G.lapMatrix ℝ).charpoly.IsRoot a ↔
      ∃ C : G.ConnectedComponent,(componentLapCharpoly G C).IsRoot a := by
  classical
  refine ⟨host_root_is_component_root G,?_⟩
  rintro ⟨C,r⟩
  letI : Fintype C.supp := Fintype.ofFinite _
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  exact component_root_is_host_root G C a r

#print axioms componentLapCharpoly_root_iff
end LapComplement
