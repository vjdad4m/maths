import LowDegreeComponentLabels
import PlanarBandDrawing

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def lowDegreeBand (v : V) : ℕ := componentBand G (G.connectedComponentMk v)

noncomputable def lowDegreeX (cap : ∀ a,G.degree a≤2) (v : V) : ℕ :=
  lowDegreeBand G v*(Fintype.card V+1)+localComponentIndex G cap v

theorem low_degree_x_bounds (cap : ∀ a,G.degree a≤2) (v : V) :
    lowDegreeBand G v*(Fintype.card V+1)≤lowDegreeX G cap v ∧
    lowDegreeX G cap v<(lowDegreeBand G v+1)*(Fintype.card V+1) := by
  unfold lowDegreeX
  rw [Nat.add_mul,one_mul]
  have lt := localComponentIndex_lt G cap v
  omega

theorem low_degree_x_injective (cap : ∀ a,G.degree a≤2) :
    Function.Injective (lowDegreeX G cap) := by
  intro a b eq
  have P := low_degree_x_bounds G cap a
  have Q := low_degree_x_bounds G cap b
  rw [←eq] at Q
  have B : lowDegreeBand G a=lowDegreeBand G b :=
    half_open_bands_disjoint (by exact_mod_cast P.1) (by exact_mod_cast P.2)
      (by exact_mod_cast Q.1) (by exact_mod_cast Q.2)
      (x := (lowDegreeX G cap a:ℝ))
  have C : G.connectedComponentMk a=G.connectedComponentMk b := componentBand_injective G B
  have ix : localComponentIndex G cap a=localComponentIndex G cap b := by
    unfold lowDegreeX at eq
    rw [B] at eq
    exact Nat.add_left_cancel eq
  let D := G.connectedComponentMk a
  have ka : a∈D.supp := rfl
  have kb : b∈D.supp := (D.mem_supp_iff b).mpr C.symm
  rw [localComponentIndex_read G cap D a ka,localComponentIndex_read G cap D b kb] at ix
  exact congrArg Subtype.val ((componentOrder G cap D).order.symm.injective (Fin.ext ix))

theorem low_degree_same_band {a b : V} (e : G.Adj a b) :
    lowDegreeBand G a=lowDegreeBand G b :=
  congrArg (componentBand G) (ConnectedComponent.connectedComponentMk_eq_of_adj e)

#print axioms low_degree_x_injective
end LapComplement
