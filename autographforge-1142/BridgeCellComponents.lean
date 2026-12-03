import BridgeOptimalCellModels
import BridgeCountWeight

/-! The optimal cells are exactly the connected components after the internal bridges are removed. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut CubicExtremalCut
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem same_cell_of_overlap {l : List (Finset V)}
    (dl : l.Pairwise Disjoint) {B C : Finset V} (bl : B∈l) (cl : C∈l)
    {a : V} (ab : a∈B) (ac : a∈C) : B=C := by
  induction l with
  | nil => simp at bl
  | cons t ts ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp dl
    rcases List.mem_cons.mp bl with rfl|blt <;> rcases List.mem_cons.mp cl with rfl|clt
    · rfl
    · exact False.elim ((Finset.disjoint_left.mp (head _ clt)) ab ac)
    · exact False.elim ((Finset.disjoint_left.mp (head _ blt)) ac ab)
    · exact ih rest blt clt

def erasedInside (A : Finset V) (E : Finset (Sym2 V)) : SimpleGraph (A : Set V) :=
  (G.induce (A : Set V)).deleteEdges {e | Sym2.map Subtype.val e∈E}

theorem reachable_in_cells {A : Finset V} {E : Finset (Sym2 V)} (C : Cells G A E)
    (marks : ∀ e∈E,Marked G A e)
    (connected : ∀ B∈C.pieces,(G.induce (B : Set V)).Connected)
    (noBridges : ∀ B∈C.pieces,NoBridges (G.induce (B : Set V)))
    (x y : (A : Set V)) :
    (erasedInside G A E).Reachable x y ↔ ∃ B∈C.pieces,x.val∈B ∧ y.val∈B := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨Z,z,xZ⟩ := (C.cover x.val).mp x.prop
    have keep {a b : (A : Set V)} (w : (erasedInside G A E).Walk a b)
        (aZ : a.val∈Z) : b.val∈Z := by
      induction w with
      | nil => exact aZ
      | cons h p ih =>
        have h' := deleteEdges_adj.mp h
        obtain ⟨T,t,av,bv⟩ := C.stays _ (Subtype.property _) _ (Subtype.property _)
          h'.1 h'.2
        have eq := same_cell_of_overlap C.disjoint z t aZ av
        exact ih (eq.symm ▸ bv)
    exact ⟨Z,z,xZ,keep w xZ⟩
  · rintro ⟨B,b,xB,yB⟩
    let up (a : (B : Set V)) : (A : Set V) := ⟨a.val,C.subset G b a.prop⟩
    let e : G.induce (B : Set V) →g erasedInside G A E := {
      toFun := up
      map_rel' := by
        intro a b' ab
        refine deleteEdges_adj.mpr ⟨ab,?_⟩
        intro avoid
        let f : Sym2 V := s(a.val,b'.val)
        have h : f∈E := avoid
        have m := marked_restrict G (C.subset G b) (marks f h) (inside_pair.mpr ⟨a.prop,b'.prop⟩)
        obtain ⟨x,y,xy,br,_⟩ := m
        exact noBridges B b x y xy br }
    exact (connected B b ⟨x.val,xB⟩ ⟨y.val,yB⟩).map e

private theorem all_marked_of_limit {A : Finset V} {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e)
    (lim : ∀ F : Finset (Sym2 V), (∀ e∈F,Marked G A e) → F.card≤E.card) :
    ∀ e,Marked G A e ↔ e∈E := by
  intro e
  constructor
  · intro h
    by_contra absent
    have S := lim (insert e E) (fun f m=>(mem_insert.mp m).elim (fun eq=>eq.symm ▸ h) (marks f))
    rw [card_insert_of_notMem absent] at S
    omega
  · exact marks e

theorem planar_exhausted_marks (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (order : A.card=9+5*E.card+E.card%2) :
    ∀ e,Marked G A e ↔ e∈E := by
  apply all_marked_of_limit G marks
  intro F family
  have lo := planar_min_vertices G cub tri plane one family
  omega

theorem unrestricted_exhausted_marks (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (order : A.card=7+4*E.card+2*(E.card%2)) :
    ∀ e,Marked G A e ↔ e∈E := by
  apply all_marked_of_limit G marks
  intro F family
  have lo := unrestricted_min_vertices G cub tri one family
  omega

theorem planar_optimal_decomposition (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (order : A.card=9+5*E.card+E.card%2) :
    (G.induce (A : Set V)).Connected ∧ (∀ e,Marked G A e ↔ e∈E) ∧
    ∃ C : Cells G A E,
      (∀ B∈C.pieces,CellModel G Prisms.p1 B) ∧
      C.pieces.countP (fun B=>decide (crossing G B=2))=E.card%2 ∧
      (∀ x y : (A : Set V), (erasedInside G A E).Reachable x y ↔
        ∃ B∈C.pieces,x.val∈B ∧ y.val∈B) := by
  obtain ⟨conn,C,models,count⟩ := planar_optimal_models G cub tri plane one marks order
  have model (B) (h : B∈C.pieces) : CellModel G Prisms.p1 B := (models B h).1
  exact ⟨conn,planar_exhausted_marks G cub tri plane one marks order,
    C,model,count,reachable_in_cells G C marks
      (fun B h=>cell_connected G _ (model B h)) (fun B h=>(models B h).2)⟩

theorem unrestricted_optimal_decomposition (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (order : A.card=7+4*E.card+2*(E.card%2)) :
    (G.induce (A : Set V)).Connected ∧ (∀ e,Marked G A e ↔ e∈E) ∧
    ∃ C : Cells G A E,
      (∀ B∈C.pieces,CellModel G Prisms.p0 B) ∧
      C.pieces.countP (fun B=>decide (crossing G B=2))=E.card%2 ∧
      (∀ x y : (A : Set V), (erasedInside G A E).Reachable x y ↔
        ∃ B∈C.pieces,x.val∈B ∧ y.val∈B) := by
  obtain ⟨conn,C,models,count⟩ := unrestricted_optimal_models G cub tri one marks order
  have model (B) (h : B∈C.pieces) : CellModel G Prisms.p0 B := (models B h).1
  exact ⟨conn,unrestricted_exhausted_marks G cub tri one marks order,
    C,model,count,reachable_in_cells G C marks
      (fun B h=>cell_connected G _ (model B h)) (fun B h=>(models B h).2)⟩

#print axioms planar_optimal_decomposition
#print axioms unrestricted_optimal_decomposition
#print axioms reachable_in_cells
#print axioms planar_exhausted_marks
#print axioms unrestricted_exhausted_marks
end CubicAttachment.BridgeWeight
