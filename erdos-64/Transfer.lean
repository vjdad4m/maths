import Conflict

namespace Erdos64.Prefix.Split.State
open Finset
variable {n : ℕ}

def lookup (p : List (Fin n)) (x : Fin n) : Fin n := p[x.val]?.getD x

/-- p maps the labels of the previously closed state c into a.
The proposed inverse q is checked even on unseen vertices. -/
def renameOK (a c : State n) (p q : List (Fin n)) : Bool :=
  decide (a.r = c.r ∧ a.s = c.s ∧ a.b = c.b ∧ lookup p a.r = a.r ∧
    (∀ x, lookup q (lookup p x) = x) ∧
    (∀ x, a.b = some x → lookup p x = x) ∧
    (∀ x ∈ a.s, lookup p x ∈ a.s) ∧
    (∀ x ∈ a.s, ∀ y ∈ a.s, c.M x y = a.M (lookup p x) (lookup p y)))

theorem transfer (a c : State n) (p q : List (Fin n)) (h : a.renameOK c p q = true)
    (sub : c.closed) : a.closed := by
  obtain ⟨hr,hs,hb,hr',hi,hb',hs',he⟩ := of_decide_eq_true h
  have inj : Function.Injective (lookup p) := Function.LeftInverse.injective (g := lookup q) hi
  let e := Equiv.ofBijective (lookup p) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  unfold closed at sub ⊢
  rw [← hr,← hs,← hb] at sub
  apply Refuted.transfer e hr' hb' hs' _ sub
  intro x hx y hy
  exact iff_of_eq (congrArg (fun b => b = true) (he x hx y hy))

#print axioms transfer
end Erdos64.Prefix.Split.State
