import BurningHeight
import Mathlib.Data.ZMod.Basic

namespace BurningPrism
open Finset SimpleGraph BurningHeight
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 180000
set_option maxRecDepth 1500

abbrev Core := ZMod 224
abbrev V := Core × Bool

def edges (u v : V) : Prop :=
  (u.2=v.2 ∧ (v.1=u.1+1 ∨ u.1=v.1+1)) ∨ (u.1=v.1 ∧ u.2 ≠ v.2)

instance (u v : V) : Decidable (edges u v) := by unfold edges; infer_instance

private theorem next_ne (i : Core) : i+1≠i := by
  intro e
  have z : (1:Core) = 0 := add_left_cancel (b:=1) (c:=0) (e.trans (add_zero _).symm)
  exact (by decide : (1:Core) ≠ 0) z

private theorem prev_ne_next (i : Core) : i-1≠i+1 := by
  intro e
  have h := congrArg (· + (1:Core)) e
  rw [sub_add_cancel,add_assoc] at h
  have z : (0:Core) = 1+1 := add_left_cancel ((add_zero i).trans h)
  exact (by decide : (0:Core) ≠ 1+1) z

def graph : SimpleGraph V where
  Adj := edges
  symm := ⟨by
    intro u v e
    unfold edges at *
    rcases e with ⟨q,p⟩|⟨q,p⟩
    · exact Or.inl ⟨q.symm,Or.symm p⟩
    · exact Or.inr ⟨q.symm,Ne.symm p⟩⟩
  loopless := ⟨by
    intro u e
    rcases e with ⟨_,q⟩|⟨_,q⟩
    · exact next_ne u.1 (q.elim Eq.symm Eq.symm)
    · exact q rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edges)

private theorem next_reach (n : ℕ) (b : Bool) :
    graph.Reachable (0,b) ((n:Core),b) := by
  induction n with
  | zero => exact Reachable.rfl
  | succ n ih =>
    apply ih.trans
    exact Adj.reachable (G:=graph) (Or.inl ⟨rfl,Or.inl (by simp)⟩)

theorem connected : graph.Connected := by
  have reach (u : V) : graph.Reachable (0,false) u := by
    obtain ⟨i,b⟩ := u
    have q := next_reach i.val b
    rw [ZMod.natCast_zmod_val] at q
    cases b
    · exact q
    · exact (Adj.reachable (G:=graph) (u:=(0,false)) (v:=(0,true)) (Or.inr ⟨rfl,by decide⟩)).trans q
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

private theorem not_flip (b : Bool) : b ≠ !b := by cases b <;> decide

private theorem flip_unique (x y : Bool) (e : x≠y) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem neighbor_list (u : V) :
    graph.neighborFinset u = {((u.1+1),u.2),((u.1-1),u.2),(u.1,!u.2)} := by
  ext v
  rw [graph.mem_neighborFinset]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro e
    rcases e with ⟨hb,h⟩|⟨h,hb⟩
    · rcases h with h|h
      · exact Or.inl (Prod.ext h hb.symm)
      · exact Or.inr (Or.inl (Prod.ext (eq_sub_of_add_eq h.symm) hb.symm))
    · exact Or.inr (Or.inr (Prod.ext h.symm (flip_unique _ _ hb)))
  · intro e
    rcases e with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,Or.inl rfl⟩
    · exact Or.inl ⟨rfl,Or.inr (sub_add_cancel _ _).symm⟩
    · exact Or.inr ⟨rfl,not_flip u.2⟩

theorem cubic : graph.IsRegularOfDegree 3 := by
  intro u
  rw [←graph.card_neighborFinset_eq_degree,neighbor_list]
  have h₁ : ((u.1+1,u.2):V) ≠ (u.1-1,u.2) :=
    fun h => prev_ne_next u.1 (congrArg Prod.fst h.symm)
  have h₂ : ((u.1+1,u.2):V) ≠ (u.1,!u.2) :=
    fun h => next_ne u.1 (congrArg Prod.fst h)
  have h₃ : ((u.1-1,u.2):V) ≠ (u.1,!u.2) := by
    intro h
    exact not_flip u.2 (congrArg Prod.snd h)
  simp [h₁,h₂,h₃]


end BurningPrism
