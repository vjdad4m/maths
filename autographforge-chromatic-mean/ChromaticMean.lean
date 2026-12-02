import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Connected graphs of arbitrarily high chromatic number with mean degree <3.
This refutes two chromatic bounds from AutoGraphForge's published survivor list. -/
namespace ChromaticMean
open Finset
abbrev V (k t : ℕ) := Fin (k+2) ⊕ Fin t

def adjacent {k t : ℕ} : V k t → V k t → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr _ => i = 0
  | .inr _, .inl i => i = 0
  | .inr _, .inr _ => False

instance {k t : ℕ} : DecidableRel (@adjacent k t) := fun x y => by
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

/-- A clique on k+2 vertices with t pendants all attached at clique vertex 0. -/
def G (k t : ℕ) : SimpleGraph (V k t) where
  Adj := adjacent
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp only [adjacent] at * <;> grind⟩
  loopless := ⟨fun x => by cases x <;> simp [adjacent]⟩

instance {k t : ℕ} : DecidableRel (G k t).Adj := inferInstanceAs (DecidableRel (@adjacent k t))

private theorem to_zero (k t : ℕ) (u : V k t) : (G k t).Reachable u (.inl 0) := by
  cases u with
  | inl i =>
    by_cases h : i = 0
    · subst i; exact .rfl
    · apply SimpleGraph.Adj.reachable; exact h
  | inr j => apply SimpleGraph.Adj.reachable; rfl

theorem connected (k t : ℕ) : (G k t).Connected := by
  constructor
  intro u v
  exact (to_zero k t u).trans (to_zero k t v).symm

theorem chromatic (k t : ℕ) : (G k t).chromaticNumber = ((k+2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · apply SimpleGraph.Colorable.chromaticNumber_le
    refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim id (fun _ => (1 : Fin (k+2))) v) ?_⟩
    intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => exact he
      | inr j =>
        change i = 0 at he
        subst i; exact Fin.zero_ne_one
    | inr l =>
      cases y with
      | inl j =>
        change j = 0 at he
        subst j; exact Ne.symm Fin.zero_ne_one
      | inr j => exact False.elim he
  · apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
    rintro n ⟨c⟩
    have hinj : Function.Injective (fun i : Fin (k+2) => c (.inl i)) := by
      intro i j h
      by_contra hn
      exact (c.valid (show (G k t).Adj (.inl i) (.inl j) from hn)) h
    simpa using Fintype.card_le_of_injective _ hinj

/-- Arithmetic mean of vertex degrees, with each ordered adjacency contributing one. -/
def mean {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] : ℚ :=
  (∑ x : α, ∑ y : α, if H.Adj x y then (1:ℚ) else 0) / Fintype.card α

private theorem coreSum (k : ℕ) (i : Fin (k+2)) :
  (∑ j : Fin (k+2), if i ≠ j then (1:ℚ) else 0) = (k:ℚ)+1 := by
  have he (j : Fin (k+2)) : (if i ≠ j then (1:ℚ) else 0) = 1 - (if i=j then 1 else 0) := by
    by_cases h : i=j <;> simp [h]
  simp [he, sum_sub_distrib]
  ring

theorem mean_eq (k t : ℕ) :
    mean (G k t) = (((k:ℚ)+2)*((k:ℚ)+1) + 2*t)/((k:ℚ)+2+t) := by
  have cs (i : Fin (k+2)) :
      (∑ y : V k t, if (G k t).Adj (.inl i) y then (1:ℚ) else 0) =
        (k:ℚ)+1+(if i=0 then (t:ℚ) else 0) := by
    rw [Fintype.sum_sum_type]
    change (∑ j : Fin (k+2), if i ≠ j then (1:ℚ) else 0) +
      (∑ _ : Fin t, if i=0 then (1:ℚ) else 0) = _
    rw [coreSum]
    by_cases h : i=0 <;> simp [h]
  have ls (l : Fin t) :
      (∑ y : V k t, if (G k t).Adj (.inr l) y then (1:ℚ) else 0) = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ j : Fin (k+2), if j=0 then (1:ℚ) else 0) + (∑ _ : Fin t, (0:ℚ)) = 1
    simp
  unfold mean
  rw [Fintype.sum_sum_type]
  simp only [cs, ls, Finset.sum_add_distrib]
  simp
  ring

/-- The gap is unbounded, not merely a peculiarity of one small witness. -/
theorem unbounded_chromatic_below_three (b : ℕ) :
    ∃ k t : ℕ, (G k t).Connected ∧ mean (G k t) < 3 ∧ (b : ℕ∞) < (G k t).chromaticNumber := by
  refine ⟨b, (b+2)^2, connected _ _, ?_, ?_⟩
  · rw [mean_eq]
    push_cast
    have hp : 0 ≤ (b : ℚ) := Nat.cast_nonneg b
    apply (div_lt_iff₀ (by nlinarith [sq_nonneg ((b:ℚ)+2)])).mpr
    nlinarith
  · rw [chromatic]
    exact_mod_cast (show b < b+2 by omega)

/-- A 19-vertex graph with chi=7 and mean degree 66/19, refuting both
chi ≤ 2 avg_degree and chi ≤ 2 floor(avg_degree). -/
theorem two_false_bounds :
    let H := G 5 12
    H.Connected ∧ H.chromaticNumber = 7 ∧ mean H = 66/19 ∧
      2 * mean H < 7 ∧ (2 * ⌊mean H⌋ : ℤ) < 7 := by
  dsimp only
  refine ⟨connected _ _, chromatic 5 12, ?_, ?_, ?_⟩
  all_goals rw [mean_eq]; norm_num

#print axioms unbounded_chromatic_below_three
#print axioms two_false_bounds
end ChromaticMean
