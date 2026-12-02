import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! Eighteen vertices in six triangles, with one bridge between the halves. -/
namespace ClawRegularTriameter
open Finset SimpleGraph
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000
abbrev V := Fin 18
private def mask : V→ℕ := ![70,21,35,176,42,28,385,328,131264,35840,10752,17920,90112,21504,14336,197120,167936,98560]
private def height : V→ℕ := ![1,0,1,2,1,2,2,3,3,6,7,7,6,7,7,5,5,4]
private def parent : V→V := ![1,0,1,4,1,2,0,6,6,15,9,9,16,12,12,17,17,8]

def G : SimpleGraph V where
  Adj a b := (mask a).testBit b.val=true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable ((mask a).testBit b.val=true))

theorem cubic : ∀ a,G.degree a=3 := by decide

theorem clawfree : ∀ a b c d : V,G.Adj a b → G.Adj a c → G.Adj a d →
    b≠c → b≠d → c≠d → G.Adj b c ∨ G.Adj b d ∨ G.Adj c d := by decide

private theorem parent_valid :
    ∀ a : V,a≠1 → G.Adj (parent a) a ∧ height (parent a)<height a := by decide

theorem connected : G.Connected := by
  have P (v : V) : G.Reachable 1 v := by
    induction n : height v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases vv : v=1
      · subst v; exact .rfl
      · obtain ⟨e,lt⟩ := parent_valid v vv
        exact (ih (height (parent v)) (n ▸ lt) _ rfl).trans e.reachable
  exact ⟨fun a b=>(P a).symm.trans (P b)⟩

private theorem step : ∀ a b : V,G.Adj a b → height b≤height a+1 := by decide

private theorem walk_bound {a b : V} (p : G.Walk a b) :
    height b≤height a+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have H := step a b e
    simp only [Walk.length_cons]
    omega

private theorem far : 7≤G.dist 1 10 := by
  obtain ⟨p,h⟩ := connected.exists_walk_length_eq_dist 1 10
  have E := walk_bound p
  have X : height 1=0 := by decide
  have Y : height 10=7 := by decide
  rw [h,X,Y] at E
  simpa using E

private def blocks : Fin 6→Finset V := ![{0,1,2},{3,4,5},{6,7,8},{9,10,11},{12,13,14},{15,16,17}]
private def blockOf (v : V) : Fin 6 := ⟨v.val/3,by have := v.isLt; omega⟩
def cover : Finset (Finset V) := univ.image blocks
private theorem block_contains : ∀ v : V,v∈blocks (blockOf v) := by decide
private theorem block_clique : ∀ i : Fin 6,∀ a b : V,a∈blocks i → b∈blocks i → a≠b → G.Adj a b := by decide

theorem clique_cover : cover.card≤6 ∧ (∀ U∈cover,∀ a∈U,∀ b∈U,a≠b → G.Adj a b) ∧
    ∀ a,∃ U∈cover,a∈U := by
  refine ⟨by simpa [cover] using (card_image_le (s:=(univ : Finset (Fin 6))) (f:=blocks)),?_,?_⟩
  · intro U uU
    obtain ⟨i,_,rfl⟩ := mem_image.mp uU
    exact fun a ha b hb ne=>block_clique i a b ha hb ne
  · intro a
    exact ⟨blocks (blockOf a),mem_image_of_mem _ (mem_univ _),block_contains a⟩

theorem normalized_1138_counterexample :
    (1:V)≠0 ∧ (0:V)≠10 ∧ (1:V)≠10 ∧
      2*cover.card+1 < G.dist 1 0+G.dist 0 10+G.dist 10 1 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  have tri : G.dist 1 10≤G.dist 1 0+G.dist 0 10 := connected.dist_triangle
  have rev : G.dist 10 1=G.dist 1 10 := dist_comm
  have F := far
  have C := clique_cover.1
  omega

#print axioms cubic
#print axioms clawfree
#print axioms connected
#print axioms clique_cover
#print axioms normalized_1138_counterexample
end ClawRegularTriameter
