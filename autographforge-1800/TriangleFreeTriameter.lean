import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-! Physical row 1800: sharp local lower bounds for the distinct-triple triameter. -/
namespace TriangleFreeTriameter
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

noncomputable def triameter : ℕ :=
  univ.sup fun a => (univ.erase a).sup fun b => ((univ.erase a).erase b).sup fun c =>
    G.dist a b+G.dist b c+G.dist a c

theorem le_triameter {a b c : V} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    G.dist a b+G.dist b c+G.dist a c≤triameter G := by
  have cb : c∈((univ : Finset V).erase a).erase b := by simp [ac.symm,bc.symm]
  have bb : b∈(univ : Finset V).erase a := by simp [ab.symm]
  calc
    _ ≤ ((univ.erase a).erase b).sup (fun c=>G.dist a b+G.dist b c+G.dist a c) :=
      Finset.le_sup cb
    _ ≤ (univ.erase a).sup (fun b=>((univ.erase a).erase b).sup
      (fun c=>G.dist a b+G.dist b c+G.dist a c)) :=
      Finset.le_sup (f := fun b=>((univ.erase a).erase b).sup (fun c=>G.dist a b+G.dist b c+G.dist a c)) bb
    _ ≤ triameter G := by
      unfold triameter
      exact Finset.le_sup (f := fun a=>(univ.erase a).sup fun b=>((univ.erase a).erase b).sup
        (fun c=>G.dist a b+G.dist b c+G.dist a c)) (mem_univ a)

private theorem neighbor_distance {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z) (ne : y≠z)
    (non : ¬G.Adj y z) : G.dist y z=2 := by
  let p : G.Walk y z := .cons xy.symm (.cons xz .nil)
  have hi := G.dist_le p
  change G.dist y z≤2 at hi
  have n0 : G.dist y z≠0 := fun eq=>(G.dist_eq_zero_iff_eq_or_not_reachable.mp eq).elim ne
    (fun h=>h ⟨p⟩)
  have n1 : G.dist y z≠1 := fun eq=>non (G.dist_eq_one_iff_adj.mp eq)
  omega

theorem four_of_degree_two (x : V) (two : 2≤G.degree x)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) : 4≤triameter G := by
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1<(G.neighborFinset x).card by exact two)
  have xy := (G.mem_neighborFinset x y).mp hy
  have xz := (G.mem_neighborFinset x z).mp hz
  have h := le_triameter G xy.ne xz.ne yz
  rw [G.dist_eq_one_iff_adj.mpr xy,G.dist_eq_one_iff_adj.mpr xz,
    neighbor_distance G xy xz yz (tri x y z xy xz)] at h
  exact h

theorem six_of_degree_three (x : V) (three : 3≤G.degree x)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) : 6≤triameter G := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp
    (show 2<(G.neighborFinset x).card by exact three)
  have xa := (G.mem_neighborFinset x a).mp ha
  have xb := (G.mem_neighborFinset x b).mp hb
  have xc := (G.mem_neighborFinset x c).mp hc
  have h := le_triameter G ab ac bc
  rw [neighbor_distance G xa xb ab (tri x a b xa xb),
    neighbor_distance G xb xc bc (tri x b c xb xc),
    neighbor_distance G xa xc ac (tri x a c xa xc)] at h
  exact h

theorem normalized_row [Nonempty V] (sub : G.maxDegree≤3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) :
    3*G.maxDegree-3≤triameter G := by
  obtain ⟨x,eq⟩ := G.exists_maximal_degree_vertex
  by_cases h : G.maxDegree≤1
  · omega
  by_cases d : G.maxDegree=2
  · have f := four_of_degree_two G x (by omega) tri
    omega
  · have s := six_of_degree_three G x (by omega) tri
    omega

#print axioms four_of_degree_two
#print axioms six_of_degree_three
#print axioms normalized_row
end TriangleFreeTriameter
