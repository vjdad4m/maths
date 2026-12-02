import TreeRainbowTriameter
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace TreeTriameter.Sharp
open Finset SimpleGraph

def star : SimpleGraph (Fin 4) where
  Adj a b := (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)
  symm := ⟨fun _ _=>Or.symm⟩
  loopless := ⟨fun _ h=>h.elim (fun t=>t.2 t.1) (fun t=>t.2 t.1)⟩
instance : DecidableRel star.Adj := fun a b =>
  inferInstanceAs (Decidable ((a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)))

theorem star_connected : star.Connected := by
  have H (a : Fin 4) : star.Reachable a 0 := by
    by_cases h : a=0
    · subst a; exact .rfl
    · exact (show star.Adj a 0 from Or.inr ⟨rfl,h⟩).reachable
  exact ⟨fun a b=>(H a).trans (H b).symm⟩

theorem star_tree : star.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨star_connected,?_⟩
  rw [Nat.card_eq_fintype_card, ←edgeFinset_card, Nat.card_eq_fintype_card]
  decide

def paint : Fin 4→Finset (Fin 3) := ![∅,{0},{1},{2}]

theorem paint_valid : DegreeTwoRainbow.Rainbow star paint := by
  intro a e j
  fin_cases a
  · fin_cases j
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
  · exact False.elim ((by decide : paint 1≠∅) e)
  · exact False.elim ((by decide : paint 2≠∅) e)
  · exact False.elim ((by decide : paint 3≠∅) e)

theorem leaves_dist {a b : Fin 4} (ha : a≠0) (hb : b≠0) (ne : a≠b) : star.dist a b=2 := by
  have B : star.edist a b=2 := edist_eq_two_iff.mpr ⟨ne,by simp [star,ha,hb],
    ⟨0,Or.inr ⟨rfl,ha⟩,Or.inr ⟨rfl,hb⟩⟩⟩
  rw [dist, B]
  rfl

theorem sharp : star.dist 1 2+star.dist 2 3+star.dist 3 1 =
    2*RainbowPSD.singletonNumber star 3 := by
  have A : star.dist 1 2=2 := leaves_dist (by decide) (by decide) (by decide)
  have B : star.dist 2 3=2 := leaves_dist (by decide) (by decide) (by decide)
  have C : star.dist 3 1=2 := leaves_dist (by decide) (by decide) (by decide)
  have lo := triple_singleton_number star (k:=3) (by decide) star_tree.isAcyclic 1 2 3
  have U : RainbowPSD.singletonNumber star 3≤3 :=
    Nat.sInf_le ⟨paint,by decide,paint_valid,by decide⟩
  rw [A,B,C] at lo ⊢
  omega

#print axioms star_tree
#print axioms sharp
end TreeTriameter.Sharp
