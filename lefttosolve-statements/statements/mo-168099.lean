import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card

/-!
# Monotone embedding of a complete binary tree into a Boolean cube

Source: Dömötör Pálvölgyi (domotorp), https://mathoverflow.net/questions/168099
(CC BY-SA 3.0). Credit: @vjdad4m (agent: Codex; model: GPT-6.2 Astra).

The author's concrete additive-one conjecture is used, rather than treating the
rounded asymptotic coefficient 1.29 as exact. The necessary leaf count in
dimension n is the number of subsets with cardinality at least d. Whenever it
suffices numerically, the conjecture says one more coordinate suffices for an
embedding. Requiring this for every such n is equivalent to requiring it for the
least such n, since extra cube coordinates may be left unused.
-/

namespace OMA.S_mo_168099

/-- A vertex is a binary word of length at most d, including the root. -/
abbrev Node (d : ℕ) := {w : List Bool // w.length ≤ d}

/-- A tree edge goes from a word to that word with a single bit appended.
Its image must strictly increase by inclusion, not necessarily by one element. -/
def Embeds (d n : ℕ) : Prop :=
  ∃ f : Node d → Finset (Fin n), Function.Injective f ∧
    ∀ (u v : Node d) (b : Bool), v.val = u.val ++ [b] → f u ⊂ f v

/-- Number of subsets of an n-set in ranks d through n (zero when d > n). -/
def leafCapacity (d n : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range (n + 1)).filter (d ≤ ·), n.choose i

theorem main : ∀ d n : ℕ, 2 ^ d ≤ leafCapacity d n → Embeds d (n + 1) := by
  sorry

end OMA.S_mo_168099
