import DagColoredDigraph

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagDegreeSignatures DagBalanced
open DagColoredDegree DagColoredDigraph

namespace DagColoredDigraph
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem vec_out_both (G : Graph n) (v : Fin n) :
    vec (tag G) univ v 0+vec (tag G) univ v 2=outdeg G v := by
  unfold vec outdeg indeg transpose
  rw [←card_union_of_disjoint]
  · congr 1
    ext p
    rw [mem_union]
    unfold fiber
    rw [mem_filter,mem_filter,mem_filter]
    cases ga : G v p <;> cases gb : G p v <;> simp [fiber,tag,ga,gb]
  · apply disjoint_left.mpr
    intro p a b
    have x := (mem_filter.mp a).2
    have y := (mem_filter.mp b).2
    rw [x] at y
    contradiction

private theorem vec_in_both (G : Graph n) (v : Fin n) :
    vec (tag G) univ v 1+vec (tag G) univ v 2=indeg G univ v := by
  unfold vec indeg
  rw [←card_union_of_disjoint]
  · congr 1
    ext p
    rw [mem_union]
    unfold fiber
    rw [mem_filter,mem_filter,mem_filter]
    cases ga : G v p <;> cases gb : G p v <;> simp [fiber,tag,ga,gb]
  · apply disjoint_left.mpr
    intro p a b
    have x := (mem_filter.mp a).2
    have y := (mem_filter.mp b).2
    rw [x] at y
    contradiction

theorem balance_vec {G : Graph n} : Balanced G ↔ ∀ v,vec (tag G) univ v 0=vec (tag G) univ v 1 := by
  constructor
  · intro b v
    have p := vec_out_both G v
    have q := vec_in_both G v
    have e := b v
    omega
  · intro e v
    have p := vec_out_both G v
    have q := vec_in_both G v
    have h := e v
    omega

def ReciprocalStrataSeparated (G : Graph n) : Prop :=
  ∀ a b, vec (tag G) univ a 0=vec (tag G) univ b 0 →
    vec (tag G) univ a 2+1≠vec (tag G) univ b 2

private theorem balanced_cut_injective (x y : Fin 3→ℕ) (xb : x 0=x 1) (yb : y 0=y 1)
    (gap : x 0=y 0 → x 2+1≠y 2) (gap' : y 0=x 0 → y 2+1≠x 2)
    (a b : Option (Fin 3)) (fa : Feasible x a) (fb : Feasible y b)
    (e : cut x a=cut y b) : a=b := by
  have z₀ := congrFun e 0
  have z₁ := congrFun e 1
  have z₂ := congrFun e 2
  rcases a with _|a <;> rcases b with _|b
  · rfl
  · fin_cases b <;> simp [cut,down,Feasible] at fa fb z₀ z₁ z₂ ⊢ <;> omega
  · fin_cases a <;> simp [cut,down,Feasible] at fa fb z₀ z₁ z₂ ⊢ <;> omega
  · fin_cases a <;> fin_cases b <;> simp [cut,down,Feasible] at fa fb z₀ z₁ z₂ ⊢ <;> omega

/-- Within each fixed one-way degree, reciprocal degrees may vary freely,
provided no two are consecutive. Opposite parities in different strata are fine. -/
theorem reconstruct_balanced_strata {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (s : Sparse G)
    (bal : Balanced G) (gap : ReciprocalStrataSeparated G) : Iso G H := by
  apply reconstruct_separated hn d gl s (p:=0)
  intro a b ap j jf e
  have fe := feasible_edge (tag G) univ (mem_univ (0 : Fin (n+1))) ap.symm
  exact balanced_cut_injective _ _ (balance_vec.mp bal a) (balance_vec.mp bal b)
    (gap a b) (gap b a) _ _ fe jf e

#print axioms reconstruct_balanced_strata
end DagColoredDigraph
