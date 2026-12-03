import MatchingOneCenter
import K33SubdivisionParity
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation

namespace MaximumMatchingAugment.MeanMatchingNonplanar
open SimpleGraph Finset MatchingTotal PlanarCertificates CubicAttachment
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

-- Generic metric certificate from the repository's DoubleBroom2598 proof.
/-- A walk attaining the table entry exists if a neighbor decreases it by one. -/
theorem metric_certificate {U : Type*} {G : SimpleGraph U} (d : U → U → ℕ)
    (zero : ∀ x y, d x y=0 ↔ x=y)
    (edgeBound : ∀ x y z, G.Adj y z → d x z ≤ d x y+1)
    (down : ∀ x y, x≠y → ∃ z, G.Adj z y ∧ d x z+1=d x y) :
    (∀ x y, G.Reachable x y) ∧ ∀ x y, G.dist x y=d x y := by
  have attained (x y : U) : ∃ p : G.Walk x y, p.length=d x y := by
    generalize hv : d x y = k
    induction k generalizing y with
    | zero =>
      obtain rfl := (zero x y).mp hv
      exact ⟨.nil,rfl⟩
    | succ k ih =>
      have ne : x≠y := by rintro rfl; have := (zero x x).mpr rfl; omega
      obtain ⟨z,zy,drop⟩ := down x y ne
      obtain ⟨p,eq⟩ := ih z (by omega)
      exact ⟨p.concat zy,by simp [eq]⟩
  have lower {u v : U} (p : G.Walk u v) (x : U) : d x v ≤ d x u+p.length := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have step := edgeBound x _ _ e
      simp only [Walk.length_cons]
      omega
  have reach (x y : U) : G.Reachable x y := (attained x y).choose.reachable
  refine ⟨reach,fun x y => ?_⟩
  obtain ⟨p,eq⟩ := attained x y
  obtain ⟨q,short⟩ := (reach x y).exists_walk_length_eq_dist
  have lb := lower q x
  rw [(zero x x).mpr rfl,zero_add,short] at lb
  exact le_antisymm ((SimpleGraph.dist_le p).trans_eq eq) lb

/-- NetworkX sums shortest-path lengths over all ordered pairs. The zero
diagonal contributes nothing, and the denominator counts distinct pairs. -/
noncomputable def orderedDistanceSum {U : Type*} [Fintype U] (G : SimpleGraph U) : ℕ :=
  ∑ u : U, ∑ v : U, G.dist u v

/-- The catalogue uses this value on connected graphs of order at least two. -/
noncomputable def averageShortestPathLength {U : Type*} [Fintype U] (G : SimpleGraph U) : ℚ :=
  (orderedDistanceSum G : ℚ) / (Fintype.card U * (Fintype.card U - 1) : ℕ)

/-- GraphCalc sums this symmetric endpoint weight over the unordered edge set. -/
def harmonicIndex {U : Type*} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    [DecidableRel G.Adj] : ℚ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun u v => (2 : ℚ) / ((G.degree u + G.degree v : ℕ) : ℚ),
      fun u v => by dsimp only; rw [Nat.add_comm]⟩ e

abbrev V := Fin 14

def port (a : V) : V := if a.val<10 then 0 else 1

def forward (a b : V) : Prop :=
  a.val<3 ∧ ((3≤b.val ∧ b.val<6) ∨ (6≤b.val ∧ port b=a))
def edge (a b : V) : Prop := forward a b ∨ forward b a
instance (a b : V) : Decidable (edge a b) := by unfold edge forward; infer_instance

def graph : SimpleGraph V where
  Adj := edge
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by
    intro x h
    change forward x x ∨ forward x x at h
    have e := h.elim id id
    unfold forward at e
    rcases e.2 with e'|e' <;> omega⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edge)

def distTable (a b : V) : ℕ :=
  if a=b then 0 else if edge a b then 1
  else if 6≤a.val ∧ 6≤b.val ∧ port a≠port b then 4
  else if (6≤a.val ∧ b.val<3) ∨ (6≤b.val ∧ a.val<3) then 3
  else 2

private theorem metric : (∀ x y,graph.Reachable x y) ∧ ∀ x y,graph.dist x y=distTable x y :=
  metric_certificate distTable (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem connected : graph.Connected := ⟨metric.1⟩

theorem mean_exact : averageShortestPathLength graph=213/91 := by
  have eq : graph.dist=distTable := funext (fun a=>funext (metric.2 a))
  have s : (∑ a : V, ∑ b : V,distTable a b)=426 := by decide +kernel
  unfold averageShortestPathLength orderedDistanceSum
  rw [eq,s,Fintype.card_fin]
  norm_num

def left (i : Fin 3) : V := ⟨i.val,by omega⟩
def right (i : Fin 3) : V := ⟨i.val+3,by omega⟩
def link (i j : Fin 3) : List V := [left i,right j]

def obstruction : ParitySegments.K33Subdivision graph where
  left := left
  right := right
  right_inj := by
    intro a b h
    have e := congrArg Fin.val h
    exact Fin.ext (by change a.val+3=b.val+3 at e; omega)
  link := link
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private theorem endpoint_left : ∀ a b,graph.Adj a b → a.val<3 ∨ b.val<3 := by decide

private theorem disjoint_for_pair :
    ∀ a b : Fin 3,a≠b→Disjoint ({left a,right a}:Finset V) {left b,right b} := by decide

theorem matching_exact {M : Family V} (m : IsMaximum graph M) : M.card=3 := by
  classical
  have hit (p : Finset V) (hp : p∈M) : ∃ a : Fin 3,left a∈p := by
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' graph _).mp (m.1 hp)
    rcases endpoint_left a b e with h|h
    · exact ⟨⟨a.val,h⟩,by simp [left]⟩
    · exact ⟨⟨b.val,h⟩,by simp [left]⟩
  let f (p : Finset V) : Fin 3 := if h : p∈M then (hit p h).choose else 0
  have hf (p : Finset V) (hp : p∈M) : left (f p)∈p := by
    simpa [f,hp] using (hit p hp).choose_spec
  have inj : Set.InjOn f (↑M : Set (Finset V)) := by
    intro p hp q hq same
    by_contra ne
    exact Finset.disjoint_left.mp (m.2.1 _ hp _ hq ne) (hf _ hp)
      (same.symm ▸ hf _ hq)
  have ub := Finset.card_le_card_of_injOn f
    (fun p (_ : p∈M) => Finset.mem_univ (f p)) inj
  rw [card_univ,Fintype.card_fin] at ub
  let e (i : Fin 3) : Finset V := {left i,right i}
  have ei : Function.Injective e := by decide +revert
  let N := (univ : Finset (Fin 3)).map ⟨e,ei⟩
  have ns : N⊆edges graph := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    have H : ∀ i j,graph.Adj (left i) (right j) := by decide
    exact (edge_iff' graph _).mpr ⟨left i,right i,H _ _,rfl⟩
  have nm : Matching N := by
    intro p hp q hq pq
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    exact disjoint_for_pair i j (fun e'=>pq (congrArg e e'))
  have lb := m.2.2 _ ns nm
  simp only [N,card_map,card_univ,Fintype.card_fin] at lb
  omega

theorem rows5098_5099 :
    ∃ M : Family V, IsMaximum graph M ∧ graph.Connected ∧
      (M.card : ℚ)≤(3/2 : ℚ)*averageShortestPathLength graph-1/2 ∧
      ¬PlanarTheorem.HasIndependentEdgeDrawing graph := by
  obtain ⟨M,m⟩ := exists_maximum graph
  refine ⟨M,m,connected,?_,obstruction.no_drawing⟩
  rw [matching_exact m,mean_exact]
  norm_num

#print axioms rows5098_5099
end MaximumMatchingAugment.MeanMatchingNonplanar
