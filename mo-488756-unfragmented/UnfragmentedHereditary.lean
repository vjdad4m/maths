import Mathlib.Data.Finset.Card

/-! Hereditary dismantling for the star-deletion rule in MathOverflow 488756. -/
namespace UnfragmentedSets
open Finset
set_option linter.unusedSectionVars false

variable {X : Type*} {W : Type*} [DecidableEq X]

/-- A removable element has no incident pair heavier than any nonincident pair,
    for the comparison relation used to rank unordered pairs. -/
def Removable (le : W → W → Prop) (w : X → X → W) (s : Finset X) (x : X) : Prop :=
  ∀ y ∈ s, y ≠ x →
  ∀ a ∈ s, a ≠ x →
  ∀ b ∈ s, b ≠ x → a ≠ b → le (w x y) (w a b)

inductive Fragmented (le : W → W → Prop) (w : X → X → W) : Finset X → Prop
  | empty : Fragmented le w ∅
  | insert {s : Finset X} {x : X} (hx : x ∉ s)
      (rem : Removable le w (insert x s) x) (done : Fragmented le w s) :
      Fragmented le w (insert x s)

theorem Removable.mono {le : W → W → Prop} {w : X → X → W}
    {s t : Finset X} {x : X} (h : Removable le w s x) (sub : t ⊆ s) :
    Removable le w t x :=
  fun y hy ny a ha na b hb nb ab => h y (sub hy) ny a (sub ha) na b (sub hb) nb ab

/-- Restrict any complete deletion order to a subset. -/
theorem Fragmented.subset {le : W → W → Prop} {w : X → X → W} {s : Finset X}
    (h : Fragmented le w s) : ∀ ⦃t : Finset X⦄, t ⊆ s → Fragmented le w t := by
  induction h with
  | empty =>
    intro t ht
    obtain rfl : t = ∅ := subset_empty.mp ht
    exact .empty
  | @insert s x hx rem done ih =>
    intro t ht
    by_cases xt : x ∈ t
    · have hErase : t.erase x ⊆ s := by
        intro y hy
        exact (mem_insert.mp (ht (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)
      have eq : Insert.insert x (t.erase x)=t := insert_erase xt
      have incl : Insert.insert x (t.erase x) ⊆ Insert.insert x s := by
        intro y hy
        exact ht (eq ▸ hy)
      exact eq ▸ (.insert (notMem_erase x t) (rem.mono incl) (ih hErase))
    · apply ih
      intro y hy
      exact (mem_insert.mp (ht hy)).resolve_left (fun e => xt (e ▸ hy))

/-- The requested preservation holds for every comparison relation, with no
    need for symmetry, order properties or a restriction on the new element. -/
theorem unfragmented_insert {le : W → W → Prop} (w : X → X → W)
    (s : Finset X) (x : X) (h : ¬ Fragmented le w s) :
    ¬ Fragmented le w (insert x s) :=
  fun full => h (full.subset (subset_insert x s))

theorem irreducible_core {le : W → W → Prop} {w : X → X → W} {s : Finset X}
    (h : ¬ Fragmented le w s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ x ∈ t, ¬ Removable le w t x := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases q : ∃ x ∈ s, Removable le w s x
    · obtain ⟨x,xs,xr⟩ := q
      have smaller : (s.erase x).card<n := by rw [←hcard]; exact card_erase_lt_of_mem xs
      have notd : ¬ Fragmented le w (s.erase x) := by
        intro done
        have e : insert x (s.erase x)=s := insert_erase xs
        have xdel : Removable le w (insert x (s.erase x)) x := (congrArg (fun t=>Removable le w t x) e).mpr xr
        exact h (e ▸ Fragmented.insert (notMem_erase x s) xdel done)
      obtain ⟨t,ts,hn,prop⟩ := ih _ smaller notd rfl
      exact ⟨t,ts.trans (erase_subset _ _),hn,prop⟩
    · have sn : s.Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro e
        subst s
        exact h .empty
      exact ⟨s,Subset.rfl,sn,fun x hx withRem=>q ⟨x,hx,withRem⟩⟩

theorem no_move_not_fragmented {le : W → W → Prop} {w : X → X → W} {s : Finset X}
    (sn : s.Nonempty) (h : ∀ x∈s, ¬Removable le w s x) : ¬Fragmented le w s := by
  intro f
  cases f with
  | empty => simp at sn
  | insert _ r _ => exact h _ (mem_insert_self _ _) r

#print axioms Fragmented.subset
#print axioms unfragmented_insert
end UnfragmentedSets
