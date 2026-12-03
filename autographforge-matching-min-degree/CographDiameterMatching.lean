import StarCographIso
import MatchingOneCenter

namespace MaximumMatchingAugment
open SimpleGraph MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The matching/diameter equality on a cograph is possible only for an
edgeless graph. Mathlib gives disconnected graphs finite diameter zero. -/
theorem cograph_matching_diameter_iff {M : Family V} (m : IsMaximum G M)
    (cograph : StarCographIso.P4Free G) :
    3*M.card=4*G.diam ↔ G=⊥ := by
  constructor
  · intro equality
    by_contra hb
    have e : ∃ a b,G.Adj a b := by
      by_contra! h
      exact hb (by ext a b; simp [h a b])
    obtain ⟨a,b,ab⟩ := e
    have mpos := one_le_of_edge G m ab
    have d : G.diam≠0 := by omega
    have conn : G.Connected := Classical.byContradiction fun h =>
      d (G.diam_eq_zero_of_not_connected h)
    have cap := StarCographIso.diameter_le_two conn cograph
    omega
  · intro e
    subst G
    have empty : M=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp=>by
      obtain ⟨a,b,ab,_⟩ := (edge_iff' _ _).mp (m.1 hp)
      exact ab
    rw [empty,Finset.card_empty,diam_bot]

theorem row5097 {M : Family V} (m : IsMaximum G M)
    (nonempty : G≠⊥) (e : 3*M.card=4*G.diam) : ¬StarCographIso.P4Free G := by
  intro c
  exact nonempty ((cograph_matching_diameter_iff G m c).mp e)

#print axioms row5097
#print axioms cograph_matching_diameter_iff
end MaximumMatchingAugment
