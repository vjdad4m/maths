import CographSpectralHereditary
import LapSpectrumReflection
import RankOneEigenShift

open Finset Matrix Polynomial SimpleGraph Module.End
namespace CographSpectrum
open LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

private theorem subsingleton_lap_root_eq_zero {V : Type u} [Fintype V] [DecidableEq V]
    [Subsingleton V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : ℝ) (ra : (G.lapMatrix ℝ).charpoly.IsRoot a) : a=0 := by
  obtain ⟨x,ax,nx⟩ := (root_iff_nonzero_vector _ _).mp ra
  have zx : (G.lapMatrix ℝ).mulVec x=0 :=
    (G.lapMatrix_mulVec_eq_zero_iff_forall_adj).mpr (fun i j _=>congrArg x (Subsingleton.elim i j))
  rw [ax] at zx
  have ex : ∃ i,x i≠0 := by
    by_contra! p
    exact nx (funext p)
  obtain ⟨i,hi⟩ := ex
  have z := congrFun zx i
  change a*x i=0 at z
  exact (mul_eq_zero.mp z).resolve_right hi

private theorem complement_root_reflect {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (a : ℝ) (ha : a≠0) (hn : a≠(Fintype.card V:ℝ))
    (ar : (G.lapMatrix ℝ).charpoly.IsRoot a) :
    (Gᶜ.lapMatrix ℝ).charpoly.IsRoot ((Fintype.card V:ℝ)-a) := by
  obtain ⟨x,act,nx⟩ := (root_iff_nonzero_vector _ _).mp ar
  have h : x∈eigenspace (G.lapMatrix ℝ).toLin' a := mem_eigenspace_iff.mpr act
  rw [reflect_eigenspace G a ha hn] at h
  exact (root_iff_nonzero_vector _ _).mpr ⟨x,mem_eigenspace_iff.mp h,nx⟩

private theorem cograph_integral_of_card (n : ℕ) (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vc : Fintype.card V=n)
    (h : IsCograph G) (a : ℝ) (ar : (G.lapMatrix ℝ).charpoly.IsRoot a) :
    ∃ i : ℤ,a=i := by
  classical
  induction n using Nat.strong_induction_on generalizing V a with
  | h n ih =>
    have lower (H : SimpleGraph V) [DecidableRel H.Adj] (dc : ¬H.Connected)
        (ch : IsCograph H) (t : ℝ) (tr : (H.lapMatrix ℝ).charpoly.IsRoot t) :
        ∃ i : ℤ,t=i := by
      obtain ⟨C,cr⟩ := LapComplement.host_root_is_component_root H tr
      let : Fintype C.supp := Fintype.ofFinite _
      let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
      have size := disconnected_component_order_lt H dc C
      rw [vc] at size
      exact ih (Fintype.card C.supp) size C.supp C.toSimpleGraph rfl
        (cograph_induce H ch C.supp) t cr
    by_cases small : n≤1
    · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨0,by simp [subsingleton_lap_root_eq_zero G a ar]⟩
    · by_cases gc : G.Connected
      · let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have comp : ¬Gᶜ.Connected := fun c=>h (CographStructure1816.four_of_connected_complement G gc c)
        by_cases z : a=0
        · exact ⟨0,by simp [z]⟩
        by_cases top : a=(Fintype.card V:ℝ)
        · exact ⟨Fintype.card V,by simp [top]⟩
        obtain ⟨i,hi⟩ := lower Gᶜ comp (cograph_complement G h) ((Fintype.card V:ℝ)-a)
          (complement_root_reflect G a z top ar)
        refine ⟨(Fintype.card V:ℤ)-i,?_⟩
        push_cast
        linarith only [hi]
      · exact lower G gc h a ar

/-- All Laplacian characteristic roots of a finite cograph are integers. -/
theorem cograph_lap_integral {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsCograph G) (a : ℝ)
    (ar : (G.lapMatrix ℝ).charpoly.IsRoot a) : ∃ i : ℤ,a=i :=
  cograph_integral_of_card (Fintype.card V) V G rfl h a ar

#print axioms cograph_lap_integral
end CographSpectrum
