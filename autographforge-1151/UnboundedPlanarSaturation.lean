import ChainMatching
import ChainPlanar

/-! The connected planar cubic strengthening of the single row-1151 witness. -/
namespace UnboundedPlanarSaturation
open ChainGraph ChainMatching

theorem exact_family (k : ℕ) (hk : 0 < k) :
    (chain (2*k)).Connected ∧
    (∀ v, (chain (2*k)).degree v=3) ∧
    ChainPlanar.StraightLinePlanar (chain (2*k)) ∧
    Fintype.card (Vert (2*k))=36*k ∧
    totalNumber (2*k)=12*k ∧
    25*k≤2*saturationNumber (2*k) := by
  refine ⟨connected _ (by omega),cubic _,ChainPlanar.chain_planar _,?_,?_,saturation_bound k⟩
  · simp [Vert,PlanarSaturation.V]
    omega
  · rw [exact_total]
    omega

/-- Arbitrarily large additive violation on connected cubic planar graphs. -/
theorem unbounded_gap (a : ℕ) :
    ∃ t, (chain t).Connected ∧ (∀ v, (chain t).degree v=3) ∧
      ChainPlanar.StraightLinePlanar (chain t) ∧
      totalNumber t+a < saturationNumber t := by
  obtain ⟨t,_,hc,hdeg,hgap⟩ := connected_gap a
  exact ⟨t,hc,hdeg,ChainPlanar.chain_planar _,hgap⟩

#print axioms exact_family
#print axioms unbounded_gap
end UnboundedPlanarSaturation
