import GlobalBridgeMinimum
import BridgeCountSharp

/-! Sharp minimum orders for every positive total number of bridges. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 6000000

structure ExactCount (V : Type) (G : SimpleGraph V) (b : ℕ) where
  edges : Finset (Sym2 V)
  count : edges.card=b
  exactly : ∀ e,GlobalMarked G e ↔ e∈edges

/-- For each positive number b=k+1 the planar minimum is 18+5k+(k mod 2). -/
theorem global_planar_attains (k : ℕ) :
    ∃ R : BranchAssembly.Realization (9+5*k+k%2) k,
      Fintype.card R.V=18+5*k+k%2 ∧ PlanarTheorem.HasIndependentEdgeDrawing R.graph ∧
      Nonempty (ExactCount R.V R.graph (k+1)) := by
  obtain ⟨R,draw,n⟩ := BranchAssembly.planar_attains_with_ambient k
  obtain ⟨E,c,m⟩ := extend_one_exit_marks R.graph R.one R.certified
  rw [R.count] at c
  refine ⟨R,by omega,draw,⟨⟨E,c,?_⟩⟩⟩
  intro e
  refine ⟨fun br=>?_,m e⟩
  by_contra out
  have z : (insert e E).card=(k+1)+1 := by rw [card_insert_of_notMem out,c]
  have lo := global_planar_min R.graph R.cubic R.tri draw z
    (fun f hf=>(mem_insert.mp hf).elim (fun t=>t.symm ▸ br) (m f))
  omega

/-- Without planarity, the sharp minimum for b=k+1 is 14+4k+2(k mod 2). -/
theorem global_unrestricted_attains (k : ℕ) :
    ∃ R : BranchAssembly.Realization (7+4*k+2*(k%2)) k,
      Fintype.card R.V=14+4*k+2*(k%2) ∧ Nonempty (ExactCount R.V R.graph (k+1)) := by
  obtain ⟨R,n⟩ := BranchAssembly.unrestricted_attains_with_ambient k
  obtain ⟨E,c,m⟩ := extend_one_exit_marks R.graph R.one R.certified
  rw [R.count] at c
  refine ⟨R,by omega,⟨⟨E,c,?_⟩⟩⟩
  intro e
  refine ⟨fun br=>?_,m e⟩
  by_contra out
  have z : (insert e E).card=(k+1)+1 := by rw [card_insert_of_notMem out,c]
  have lo := global_unrestricted_min R.graph R.cubic R.tri z
    (fun f hf=>(mem_insert.mp hf).elim (fun t=>t.symm ▸ br) (m f))
  omega

#print axioms global_planar_attains
#print axioms global_unrestricted_attains
end CubicAttachment.BridgeWeight
