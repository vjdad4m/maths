import PlanarTwinKit
import GraftBurning
import GraftDrawing
import ProperDrawing
import Mathlib.Tactic.Linarith

/-! Legal burning stays O(√n) while power domination grows linearly,
even within connected planar triangle-free cubic graphs. -/
namespace CubicAttachment.PlanarCubicBurning
open SimpleGraph Graft BurningForts
open PlanarTwinKit (K twin bound drawn)

abbrev V (k : ℕ) := VT K K k
abbrev G (k : ℕ) := net K K k
noncomputable abbrev power (k : ℕ) := GraftForts.power K k

theorem order (k : ℕ) : Fintype.card (V k)=72*k+70 := by
  change Fintype.card (VT K K k)=72*k+70
  rw [order_exact]
  change 3*k+1+23+(3*k+2)*23=72*k+70
  omega

theorem graphClass (k : ℕ) :
    (G k).Connected ∧ (∀ x,(G k).degree x=3) ∧
    (∀ a b c,(G k).Adj a b→(G k).Adj a c→¬(G k).Adj b c) ∧
    ProperDrawing.HasGeometricDrawing (G k) :=
  ⟨connected K K k,cubic K K k,trianglefree K K k,
    ProperDrawing.improve (G k) (by rw [order]; omega)
      (GraftDrawing.graft_drawing drawn drawn k)⟩

theorem power_linear (k : ℕ) : 3*k+3≤power k := GraftForts.power_bound twin k

theorem burns (r : ℕ) (h : 0<r) : BurningUpper.BurnsIn (G (r*r)) (3*r+11) :=
  GraftBurning.square_burn K r 6 h bound

theorem legal (r : ℕ) (h : 0<r) :
    ∃ c≤3*r+11,∃ f : Fin c→V (r*r), CoverPlan (G (r*r)) f ∧ LegalPrefix (G (r*r)) f c :=
  GraftBurning.square_legal K r 6 h bound

theorem normalized_1164 : 2*BurningUpper.burning (G 16)-4 < power 16 := by
  have B : BurningUpper.burning (G 16)≤23 :=
    Nat.sInf_le (s:={n | BurningUpper.BurnsIn (G 16) n}) (burns 4 (by decide))
  have P := power_linear 16
  omega

theorem unbounded_ratio (m : ℕ) :
    ∃ k, m * BurningUpper.burning (G k) < power k := by
  let r := m+4
  refine ⟨r*r,?_⟩
  have B : BurningUpper.burning (G (r*r))≤3*r+11 :=
    Nat.sInf_le (s:={n | BurningUpper.BurnsIn (G (r*r)) n}) (burns r (by dsimp [r]; omega))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left m B)
  apply lt_of_lt_of_le _ (power_linear (r*r))
  dsimp [r]
  nlinarith

theorem exact_in_legal_model : 2*legalBurning (G 16)-4 < power 16 := by
  rw [equal_burning _ (graphClass 16).1 ⟨_,burns 4 (by decide)⟩]
  exact normalized_1164

#print axioms graphClass
#print axioms legal
#print axioms normalized_1164
#print axioms exact_in_legal_model
#print axioms unbounded_ratio
end CubicAttachment.PlanarCubicBurning
