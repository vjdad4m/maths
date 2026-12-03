import CappedLadderData
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.FinCases

namespace CappedLadder
open SimpleGraph Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

private theorem bit_symm : ∀ a b : V,bit a b=bit b a := by
  intro a
  fin_cases a <;> decide +kernel
private theorem bit_irref : ∀ a : V,bit a a=false := by decide +kernel

def G : SimpleGraph V where
  Adj a b := bit a b=true
  symm := ⟨fun a b h=>(bit_symm a b).symm.trans h⟩
  loopless := ⟨fun a h=>Bool.false_ne_true ((bit_irref a).symm.trans h)⟩
instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (bit a b=true))

theorem cubic : ∀ v : V,G.degree v=3 := by
  intro v
  fin_cases v <;> decide +kernel

private def code (x : V) : ℕ := if x.val=30 ∨ x.val=31 then x.val+4 else x.val
private theorem down : ∀ x : V,x≠0 → ∃ y : V,code y<code x ∧ G.Adj x y := by decide +kernel

theorem connected : G.Connected := by
  have h (k : ℕ) : ∀ v : V,code v=k → G.Reachable 0 v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v t
      by_cases z : v=0
      · subst v; exact .rfl
      · obtain ⟨w,wo,edge⟩ := down v z
        exact (ih (code w) (t ▸ wo) w rfl).trans edge.symm.reachable
  exact ⟨fun a b=>(h (code a) a rfl).symm.trans (h (code b) b rfl)⟩

#print axioms connected
end CappedLadder
