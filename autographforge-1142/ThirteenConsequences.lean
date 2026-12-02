import ThirteenComplete
import ThirteenHamiltonian
import ThirteenPerfectPairing

/-! Class-wide consequences of the thirteen-vertex planar census. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph
set_option autoImplicit false

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

theorem thirteen_planar_hamiltonian
    (size : Fintype.card W=13)
    (hdeg : ∃ port : W,∀ x,H.degree x=if x=port then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    H.IsHamiltonian := by
  intro _
  obtain ⟨m,⟨F⟩⟩ := thirteen_planar_classification H size hdeg tri plane
  obtain ⟨w,hw⟩ := model_hamiltonian_at_port m
  exact ⟨F.symm 12,w.map F.symm.toHom,hw.map F.symm.bijective⟩

theorem thirteen_planar_deleted_perfect_pairing
    (size : Fintype.card W=13)
    (hdeg : ∃ port : W,∀ x,H.degree x=if x=port then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H)
    (d : W) :
    ∃ f : {x : W // x≠d} → {x : W // x≠d}, Function.Involutive f ∧
      ∀ a,H.Adj a.val (f a).val := by
  obtain ⟨m,⟨F⟩⟩ := thirteen_planar_classification H size hdeg tri plane
  let E : {x : W // x≠d} ≃ {x : V // x≠F d} :=
    F.toEquiv.subtypeEquiv (fun x=>not_congr F.injective.eq_iff.symm)
  obtain ⟨f,inv,adj⟩ := deleted_perfect_pairing m (F d)
  let g (x : {x : W // x≠d}) := E.symm (f (E x))
  refine ⟨g,?_,?_⟩
  · intro x
    simp [g,inv (E x)]
  · intro x
    apply F.map_rel_iff.mp
    have q := adj (E x)
    change (model m).Adj (E x).val (E (g x)).val
    simpa [g] using q

#print axioms thirteen_planar_hamiltonian
#print axioms thirteen_planar_deleted_perfect_pairing
end CubicAttachment.ThirteenPort
