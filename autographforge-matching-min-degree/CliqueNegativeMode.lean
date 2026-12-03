import MatchingOneCenter
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Data.Fin.VecNotation

namespace MaximumMatchingAugment.CliqueNegativeMode
open SimpleGraph Finset Matrix Polynomial Module End MatchingTotal
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

abbrev V := Fin 18

def E (a b : V) : Prop := a≠b ∧ (a=0 ∨ b=0 ∨ (a.val<4 ∧ b.val<4))
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with z|z|z
    · exact Or.inr (Or.inl z)
    · exact Or.inl z
    · exact Or.inr (Or.inr z.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

theorem connected : graph.Connected := by
  refine ⟨fun a b => ?_⟩
  have p (v : V) : graph.Reachable v 0 := by
    by_cases h : v=0
    · subst v; exact .refl _
    · exact (show graph.Adj v 0 from ⟨h,Or.inr (Or.inl rfl)⟩).reachable
  exact (p a).trans (p b).symm

def C : Finset V := {0,1,2,3}

private theorem C_adj : ∀ a b : V, a∈C → b∈C → a≠b → graph.Adj a b := by decide

theorem has_clique : graph.IsNClique 4 C :=
  ⟨fun a ha b hb ab => C_adj a b ha hb ab,by decide⟩

def triangleEdges : Finset (Finset V) := {{1,2},{1,3},{2,3}}
private theorem triangle_complete : ∀ a b : V, graph.Adj a b → 0∉({a,b}:Finset V) →
    ({a,b}:Finset V)∈triangleEdges := by decide

private theorem triangle_intersect :
    ∀ p ∈ triangleEdges, ∀ q ∈ triangleEdges, ¬Disjoint p q := by
  intro p hp q hq
  simp only [triangleEdges,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> decide

theorem maximum_exact {M : Family V} (m : IsMaximum graph M) : M.card=2 := by
  let label (p : Finset V) : Fin 2 := if 0∈p then 0 else 1
  have one (p : Finset V) (hp : p∈M) (hz : 0∉p) : p∈triangleEdges := by
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff' graph _).mp (m.1 hp)
    exact triangle_complete a b ab hz
  have inj : Set.InjOn label (↑M : Set (Finset V)) := by
    intro p hp q hq eq
    by_contra hn
    have d := m.2.1 p hp q hq hn
    by_cases hp0 : 0∈p <;> by_cases hq0 : 0∈q
    · exact Finset.disjoint_left.mp d hp0 hq0
    · simp [label,hp0,hq0] at eq
    · simp [label,hp0,hq0] at eq
    · exact triangle_intersect p (one p hp hp0) q (one q hq hq0) d
  have ub := Finset.card_le_card_of_injOn label
    (fun p (_ : p∈M) => Finset.mem_univ (label p)) inj
  rw [card_univ,Fintype.card_fin] at ub
  have lb := two_le_of_disjoint_edges graph m
    ((edge_iff' graph _).mpr ⟨0,4,by decide,rfl⟩)
    ((edge_iff' graph _).mpr ⟨1,2,by decide,rfl⟩)
    (by decide : Disjoint ({0,4}:Finset V) {1,2})
  omega

def vInt (i : V) : ℤ := if i=0 then 12 else if i.val<4 then -2 else -3
def v (i : V) : ℝ := vInt i

private theorem intAction (i : V) :
    (graph.adjMatrix ℤ).mulVec vInt i = -4 * vInt i := by
  revert i
  decide +kernel

private theorem action : (graph.adjMatrix ℝ).mulVec v = (-4 : ℝ) • v := by
  funext i
  have entry (j : V) : ((graph.adjMatrix ℤ i j : ℤ) : ℝ) = graph.adjMatrix ℝ i j := by
    simp only [SimpleGraph.adjMatrix_apply]
    split <;> simp
  have eq := congrArg (fun z : ℤ => (z:ℝ)) (intAction i)
  simpa only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, entry, Int.cast_neg,
    Int.cast_ofNat, v, Pi.smul_apply, smul_eq_mul] using eq

theorem negative_root : (graph.adjMatrix ℝ).charpoly.IsRoot (-4 : ℝ) := by
  let T : Module.End ℝ (V→ℝ) := (graph.adjMatrix ℝ).toLin'
  have nz : v≠0 := by
    intro h
    have e := congrFun h (0:V)
    norm_num [v,vInt] at e
  have ev : T.HasEigenvector (-4 : ℝ) v := ⟨(mem_eigenspace_iff).mpr action,nz⟩
  simpa only [T,Matrix.charpoly_toLin'] using
    (hasEigenvalue_iff_isRoot_charpoly T _).mp (hasEigenvalue_of_hasEigenvector ev)

theorem counterexample :
    ∃ (M : Family V) (r : ℝ), IsMaximum graph M ∧ graph.Connected ∧ graph.IsNClique 4 C ∧
      IsLeast {x : ℝ | (graph.adjMatrix ℝ).charpoly.IsRoot x} r ∧
      (M.card : ℝ) ≤ (-12/17 : ℝ)*r := by
  classical
  let P := (graph.adjMatrix ℝ).charpoly
  let R := P.roots.toFinset
  have pn : P≠0 := (Matrix.charpoly_monic _).ne_zero
  have rr (x : ℝ) : x∈R ↔ P.IsRoot x := Multiset.mem_toFinset.trans (Polynomial.mem_roots pn)
  have ex : R.Nonempty := ⟨_,(rr _).mpr negative_root⟩
  let r := R.min' ex
  have least : IsLeast {x : ℝ | P.IsRoot x} r :=
    ⟨(rr _).mp (Finset.min'_mem _ _),fun x hx=>Finset.min'_le _ x ((rr x).mpr hx)⟩
  have ub : r ≤ -4 := least.2 negative_root
  obtain ⟨M,m⟩ := exists_maximum graph
  refine ⟨M,r,m,connected,has_clique,least,?_⟩
  norm_num [maximum_exact m]
  linarith

#print axioms counterexample
end MaximumMatchingAugment.CliqueNegativeMode
