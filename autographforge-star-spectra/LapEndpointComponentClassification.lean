import LapEndpointClassification
import LapComponentRoots

open SimpleGraph Matrix Polynomial
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IsForkEndpointComponent (C : G.ConnectedComponent) : Prop :=
  Nonempty (forkGraph ≃g C.toSimpleGraph) ∨ Nonempty (pairedFork ≃g C.toSimpleGraph)

theorem is_endpoint_component_iff (C : G.ConnectedComponent) :
    IsGreatest {a : ℝ | (componentLapCharpoly G C).IsRoot a} forkEndpoint ↔
      IsForkEndpointComponent G C := by
  classical
  letI : Fintype C.supp := Fintype.ofFinite _
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  exact connected_lap_endpoint_iff C.toSimpleGraph C.connected_toSimpleGraph

theorem polynomial_has_greatest_root (p : ℝ[X]) (pn : p≠0) (a : ℝ) (r : p.IsRoot a) :
    ∃ b : ℝ, IsGreatest {s : ℝ | p.IsRoot s} b := by
  classical
  let A := p.roots.toFinset
  have rr (s : ℝ) : s ∈ A ↔ p.IsRoot s :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots pn)
  have ex : A.Nonempty := ⟨a,(rr a).mpr r⟩
  exact ⟨A.max' ex,(rr _).mp (Finset.max'_mem _ _),
    fun s rs=>Finset.le_max' _ s ((rr s).mpr rs)⟩

theorem component_endpoint_or_low (C : G.ConnectedComponent)
    (bound : ∀ a : ℝ,(componentLapCharpoly G C).IsRoot a → a≤forkEndpoint) :
    IsForkEndpointComponent G C ∨ (∀ a : ℝ,(componentLapCharpoly G C).IsRoot a → a≤4) := by
  classical
  by_cases low : ∀ a : ℝ,(componentLapCharpoly G C).IsRoot a → a≤4
  · exact Or.inr low
  · push Not at low
    obtain ⟨a,r,gt⟩ := low
    have nz : componentLapCharpoly G C≠0 := by
      letI : Fintype C.supp := Fintype.ofFinite _
      letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
      exact (Matrix.charpoly_monic (C.toSimpleGraph.lapMatrix ℝ)).ne_zero
    obtain ⟨b,hb⟩ := polynomial_has_greatest_root _ nz a r
    have greater : 4<b := gt.trans_le (hb.2 r)
    letI : Fintype C.supp := Fintype.ofFinite _
    letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    have lb : forkEndpoint≤b :=
      connected_lap_sharp_gap C.toSimpleGraph C.connected_toSimpleGraph hb greater
    have eq : b=forkEndpoint := (bound b hb.1).antisymm lb
    exact Or.inl ((is_endpoint_component_iff G C).mp (eq ▸ hb))

/-- The sharp upper endpoint occurs iff at least one component is a
fork extremizer, and each other component is such an extremizer or has
every Laplacian root at most four. -/
theorem lap_endpoint_components_iff :
    IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} forkEndpoint ↔
      (∃ C : G.ConnectedComponent, IsForkEndpointComponent G C) ∧
        ∀ C : G.ConnectedComponent, IsForkEndpointComponent G C ∨
          ∀ a : ℝ,(componentLapCharpoly G C).IsRoot a → a≤4 := by
  have gt : 4<forkEndpoint := by linarith only [forkEndpoint_spec.1]
  constructor
  · intro mx
    have bound (C : G.ConnectedComponent) (a : ℝ) (r : (componentLapCharpoly G C).IsRoot a) :
        a≤forkEndpoint :=
      mx.2 ((componentLapCharpoly_root_iff G).mpr ⟨C,r⟩)
    obtain ⟨C,r⟩ := host_root_is_component_root G mx.1
    refine ⟨⟨C,(is_endpoint_component_iff G C).mp ⟨r,fun a q=>bound C a q⟩⟩,
      fun C=>component_endpoint_or_low G C (bound C)⟩
  · rintro ⟨⟨C,hit⟩,all⟩
    refine ⟨(componentLapCharpoly_root_iff G).mpr ⟨C,((is_endpoint_component_iff G C).mpr hit).1⟩,
      fun a r=>?_⟩
    obtain ⟨D,s⟩ := host_root_is_component_root G (show (G.lapMatrix ℝ).charpoly.IsRoot a from r)
    rcases all D with hit|low
    · exact ((is_endpoint_component_iff G D).mpr hit).2 s
    · exact (low a s).trans gt.le

#print axioms lap_endpoint_components_iff
end LapComplement
