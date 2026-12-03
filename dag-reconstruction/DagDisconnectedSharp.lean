import DagReciprocalJoin

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly DagDisconnected

namespace DagDisconnected

def emptyTwo : Graph 2 := fun _ _=>false
def arcTwo : Graph 2 := fun a b=>decide (a=0 ∧ b=1)

theorem two_same_deck : SameDeck emptyTwo arcTwo := by
  refine ⟨Equiv.refl _,fun p=>⟨Equiv.refl _,?_⟩⟩
  intro a b
  fin_cases p <;> fin_cases a <;> fin_cases b <;> decide

theorem empty_two_disconnected : ¬WeakConnected emptyTwo univ := by
  intro c
  have e := (weak_univ_iff emptyTwo).mp c
  have z := (reachable_iff_reflTransGen (G:=weakSimple emptyTwo) 0 1).mp (e.preconnected 0 1)
  have ident {v : Fin 2} (h : Relation.ReflTransGen (weakSimple emptyTwo).Adj 0 v) : v=0 := by
    induction h with
    | refl => rfl
    | tail _ e _ =>
      have bad : False := by simp [weakSimple,emptyTwo] at e
      exact bad.elim
  exact (by decide : (1 : Fin 2)≠0) (ident z)

theorem two_not_iso : ¬Iso emptyTwo arcTwo := by
  rintro ⟨e,h⟩
  have k := h (e.symm 0) (e.symm 1)
  rw [e.apply_symm_apply,e.apply_symm_apply] at k
  exact Bool.false_ne_true k

#print axioms two_same_deck
#print axioms empty_two_disconnected
#print axioms two_not_iso
end DagDisconnected
