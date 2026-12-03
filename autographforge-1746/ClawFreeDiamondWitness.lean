import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! A 22-vertex claw-free cubic graph: two diamonds between triangle-expanded K₄ caps. -/
namespace ClawFreeDiamondWitness
open Finset SimpleGraph
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
abbrev V := Fin 22

private def leftEdges : List (ℕ×ℕ) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5),(4,6),(5,6)]

private def edges : List (ℕ×ℕ) :=
  leftEdges++leftEdges.map (fun e=>(21-e.1,21-e.2))++
    [(6,7),(7,8),(7,9),(8,9),(8,10),(9,10),(10,11),(11,12),(11,13),
      (12,13),(12,14),(13,14),(14,15)]

private def arc (x y : V) : Bool := edges.contains (x.val,y.val) || edges.contains (y.val,x.val)

private theorem irref : ∀ u : V,arc u u=false := by decide +kernel

def graph : SimpleGraph V where
  Adj x y := arc x y=true
  symm := ⟨fun x y h=>by simpa only [arc,Bool.or_comm] using h⟩
  loopless := ⟨fun x h=>Bool.false_ne_true ((irref x).symm.trans h)⟩

instance : DecidableRel graph.Adj := fun x y=>inferInstanceAs (Decidable (arc x y=true))

theorem cubic : ∀ v : V,graph.degree v=3 := by decide +kernel

private theorem desc : ∀ v : V,v≠0 → ∃ w : V,w<v ∧ graph.Adj v w := by decide +kernel

theorem connected : graph.Connected := by
  have r (n : ℕ) : ∀ v : V,v.val=n → graph.Reachable (0:V) v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v e
      by_cases z : v=0
      · subst v
        exact .rfl
      · obtain ⟨w,l,adj⟩ := desc v z
        have lt : w.val<n := e ▸ l
        exact (ih w.val lt w rfl).trans adj.symm.reachable
  exact ⟨fun x y=>(r x.val x rfl).symm.trans (r y.val y rfl)⟩

private theorem adjacent_neighbors : ∀ v : V,∃ x y : V,
    graph.Adj v x ∧ graph.Adj v y ∧ graph.Adj x y := by decide +kernel

theorem claw_free : ∀ v x y z : V,graph.Adj v x → graph.Adj v y → graph.Adj v z →
    x≠y → x≠z → y≠z → graph.Adj x y ∨ graph.Adj x z ∨ graph.Adj y z := by
  intro v x y z vx vy vz xy xz yz
  obtain ⟨a,b,va,vb,ab⟩ := adjacent_neighbors v
  have subset : ({x,y,z}:Finset V)⊆graph.neighborFinset v := by
    intro q h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (graph.mem_neighborFinset _ _).mpr vx
    · exact (graph.mem_neighborFinset _ _).mpr vy
    · exact (graph.mem_neighborFinset _ _).mpr vz
  have sz : ({x,y,z}:Finset V).card=3 := by
    rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz]
  have equals := eq_of_subset_of_card_le subset (by rw [card_neighborFinset_eq_degree,cubic,sz])
  have aa := equals.symm ▸ (graph.mem_neighborFinset _ _).mpr va
  have bb := equals.symm ▸ (graph.mem_neighborFinset _ _).mpr vb
  simp only [mem_insert,mem_singleton] at aa bb
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl
  all_goals first
    | exact (ab.ne rfl).elim
    | exact Or.inl ab
    | exact Or.inl ab.symm
    | exact Or.inr (Or.inl ab)
    | exact Or.inr (Or.inl ab.symm)
    | exact Or.inr (Or.inr ab)
    | exact Or.inr (Or.inr ab.symm)

#print axioms cubic
#print axioms connected
#print axioms claw_free
end ClawFreeDiamondWitness
