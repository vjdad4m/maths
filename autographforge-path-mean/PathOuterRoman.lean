import ExactPathOuterMaximal
import PathRomanExact

open SimpleGraph Finset ClawFreeTree OuterDiameter PathRomanExact CompleteCycle
open private singleton_outer from ExactPathDiameterOuter

namespace PathOuterRoman
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def Satisfies (n : ℕ) : Prop :=
  (n%3=0 ∧ n≤15) ∨ (n%3=1 ∧ n≤19) ∨ (n%3=2 ∧ n≤26)

private theorem arithmetic (n : ℕ) (hn : 4≤n) :
    ((n-2 : ℕ) : ℚ)≤(11/8 : ℚ)*(((2*n+2)/3 : ℕ):ℚ)-3/4 ↔ Satisfies n := by
  have e : (((n-2 : ℕ) : ℚ)≤(11/8 : ℚ)*(((2*n+2)/3 : ℕ):ℚ)-3/4) ↔
      (8*((n-2:ℕ):ℚ)+6≤11*(((2*n+2)/3 : ℕ):ℚ)) := by constructor <;> intro h <;> linarith
  rw [e]
  have conv : (8*((n-2:ℕ):ℚ)+6≤11*(((2*n+2)/3 : ℕ):ℚ)) ↔
      8*(n-2)+6≤11*((2*n+2)/3) := by exact_mod_cast Iff.rfl
  rw [conv]
  unfold Satisfies
  have q : (2*n+2)/3=2*(n/3)+((2*(n%3)+2)/3) := by omega
  rw [q]
  have r : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases r with e|e|e <;> simp [e] <;> omega

theorem row2418_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    (gamma G : ℚ)≤(11/8 : ℚ)*romanNumber G-3/4 ↔ Satisfies (Fintype.card V) := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [roman_exact_iso G F,←len]
  by_cases h : 4≤n+1
  · rw [ExactPathOuterMaximal.exact_outer G h F]
    exact arithmetic (n+1) h
  · let a : Fin (n+1) := ⟨0,by omega⟩
    let b : Fin (n+1) := ⟨1,by omega⟩
    have ab : G.Adj (F a) (F b) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
    have z : gamma G≤((univ : Finset V).erase (F a)).card :=
      Nat.sInf_le ⟨_,singleton_outer G ab,rfl⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,←len] at z
    have s : Satisfies (n+1) := by unfold Satisfies; omega
    have e : (2*(n+1)+2)/3=2 := by omega
    rw [e]
    have zg : gamma G≤2 := by omega
    have f : (gamma G : ℚ)≤2 := by exact_mod_cast zg
    simp only [s,iff_true]
    linarith

abbrev P18 := pathGraph 18
instance : DecidableRel P18.Adj := fun a b=>
  decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem p18_tree : P18.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨pathGraph_connected 17,?_⟩
  have ds : ∑ v,P18.degree v=34 := by decide
  have h := P18.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←P18.edgeFinset_card,Fintype.card_fin]
  omega

theorem p18_clawfree : ClawFreeTree.ClawFree P18 := by
  intro v a b c va vb vc ab ac bc
  rw [pathGraph_adj] at va vb vc
  have x : a.val≠b.val := fun e=>ab (Fin.ext e)
  have y : a.val≠c.val := fun e=>ac (Fin.ext e)
  have z : b.val≠c.val := fun e=>bc (Fin.ext e)
  omega

theorem row2418_false :
    P18.IsTree ∧ ClawFreeTree.ClawFree P18 ∧ (11/8 : ℚ)*romanNumber P18-3/4<(gamma P18:ℚ) := by
  refine ⟨p18_tree,p18_clawfree,lt_of_not_ge (fun h=>?_ )⟩
  have e := (row2418_exact P18 (by decide) p18_tree p18_clawfree).mp h
  exact (by unfold Satisfies; decide : ¬Satisfies 18) e

#print axioms row2418_exact
#print axioms row2418_false
end PathOuterRoman
