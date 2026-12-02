import BurningAsymptotic
import BurningLegalization

namespace BurningForts
theorem pendant_square_legal (r : ℕ) (h : 0<r) :
    ∃ c≤3*r+1,BurnsLegallyIn (G (r*r)) c :=
  legalize_edist (G (r*r)) (conn (Nat.mul_pos h h)) (square_burn r h)

theorem pendant_legal_no_constant (p q : ℕ) (qpos : 0<q) :
    ∃ r : ℕ,0<r ∧ p*legalBurning (G (r*r))<q*power (r*r) := by
  obtain ⟨r,h,E⟩ := no_constant p q qpos
  refine ⟨r,h,?_⟩
  rw [equal_burning _ (conn (Nat.mul_pos h h)) ⟨_,square_burn r h⟩]
  exact E

#print axioms pendant_legal_no_constant
end BurningForts
