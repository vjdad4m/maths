import SixTwoExitRegion
import BridgeOptimalCellWeights
import BridgeCountConstructions
import NinePortComplete
import SevenNormalization

/-! At equality the cells are connected and have forced small models. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut CubicExtremalCut
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

private def parent6 : SixTwoExit.V→SixTwoExit.V := ![0,0,0,0,2,1]
private def level6 : SixTwoExit.V→ℕ := ![0,1,1,1,2,2]
private theorem parent6_ok : ∀ a : SixTwoExit.V,a≠0→
    (SixTwoExit.model 62).Adj a (parent6 a) ∧ level6 (parent6 a)<level6 a := by decide

theorem six_model_connected : (SixTwoExit.model 62).Connected := by
  have next (a : SixTwoExit.V) : (SixTwoExit.model 62).Reachable a 0 := by
    induction n : level6 a using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases h : a=0
      · subst a; exact .rfl
      · obtain ⟨edge,lt⟩ := parent6_ok a h
        exact edge.reachable.trans (ih _ (n ▸ lt) _ rfl)
  exact ⟨fun a b=>(next a).trans (next b).symm⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem six_two_port_no_bridges (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {B : Finset V} (sz : B.card=6) (two : crossing G B=2) :
    NoBridges (G.induce (B : Set V)) := by
  intro u v uv br
  obtain ⟨S⟩ := split G uv br
  obtain ⟨pl,pr,d⟩ := crossing_split G S
  have count := card_sdiff_add_card_eq_card S.sub
  rw [sz] at count
  have lower (C : Finset V) (one : crossing G C=1) : 7≤C.card := by
    have p := crossing_parity G cub C
    rw [one] at p
    exact seven_of_single_crossing G cub tri (show Odd C.card from ⟨C.card/2,by omega⟩) one
  by_cases left1 : crossing G S.left=1
  · have h := lower S.left left1
    omega
  · by_cases right1 : crossing G (B\S.left)=1
    · have h := lower (B\S.left) right1
      omega
    · have l : crossing G S.left=2 := by omega
      have r : crossing G (B\S.left)=2 := by omega
      have ll := two_exits_needs_six G cub tri (show S.left.Nonempty from ⟨u.val,S.xLeft⟩) l
      have rr := two_exits_needs_six G cub tri (show (B\S.left).Nonempty from ⟨v.val,S.yRight⟩) r
      omega

private theorem singleton_pair_eq {B : Finset V} (s : B.card=1) (a b : (B : Set V)) :
    a=b := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp s
  exact Subtype.ext ((mem_singleton.mp a.prop).trans (mem_singleton.mp b.prop).symm)

private theorem singleton_connected {B : Finset V} (s : B.card=1) :
    (G.induce (B : Set V)).Connected := by
  have _ : Nonempty (B : Set V) := by
    have n := card_pos.mp (show 0<B.card by omega)
    obtain ⟨a,h⟩ := n
    exact ⟨⟨a,h⟩⟩
  constructor
  intro a b
  obtain rfl := singleton_pair_eq s a b
  exact .rfl

private theorem singleton_no_bridges {B : Finset V} (s : B.card=1) : NoBridges (G.induce (B : Set V)) := by
  intro a b ab
  obtain rfl := singleton_pair_eq s a b
  exact False.elim (ab.ne rfl)

def CellModel (K : Kit) (B : Finset V) : Prop :=
  (crossing G B=1 ∧ Nonempty (G.induce (B : Set V) ≃g K.G)) ∨
  (crossing G B=2 ∧ Nonempty (G.induce (B : Set V) ≃g SixTwoExit.model 62)) ∨
  (crossing G B=3 ∧ B.card=1)

private theorem explicit_cell_model (K : Kit)
    (cub : ∀ a,G.degree a=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {B : Finset V}
    (port1 : crossing G B=1→B.card=K.size→Nonempty (G.induce (B : Set V) ≃g K.G))
    (c : ProfileOK G K.size B) : CellModel G K B := by
  rcases c with q|q|q
  · exact Or.inl ⟨q.1,port1 q.1 q.2⟩
  · exact Or.inr (Or.inl ⟨q.1,SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri q.2 q.1⟩)
  · exact Or.inr (Or.inr q)

theorem cell_connected (K : Kit) {B : Finset V} (c : CellModel G K B) :
    (G.induce (B : Set V)).Connected := by
  rcases c with q|q|q
  · obtain ⟨F⟩ := q.2
    exact F.connected_iff.mpr (BranchAssembly.ofKit K ∅ (by simp)).connected
  · obtain ⟨F⟩ := q.2
    exact F.connected_iff.mpr six_model_connected
  · exact singleton_connected G q.2

theorem planar_optimal_models (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marked : ∀ e∈E,Marked G A e) (order : A.card=9+5*E.card+E.card%2) :
    (G.induce (A : Set V)).Connected ∧
    ∃ C : Cells G A E, (∀ B∈C.pieces,CellModel G Prisms.p1 B ∧ NoBridges (G.induce (B : Set V))) ∧
      C.pieces.countP (fun B=>decide (crossing G B=2))=E.card%2 := by
  obtain ⟨C,P,N⟩ := planar_optimal_cells G cub tri plane one marked order
  have model (B) (m : B∈C.pieces) : CellModel G Prisms.p1 B := by
    apply explicit_cell_model G Prisms.p1 cub tri (c:=P B m)
    intro d size
    exact NinePort.nine_planar_cube (G.induce (B : Set V)) ((Fintype.card_coe B).trans size)
      (one_edge_degree_profile G cub d) (fun a b c=>tri a.val b.val c.val)
      (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (B : Set V)))
  refine ⟨C.glues (fun B h=>cell_connected G _ (model B h)),C,?_,N⟩
  intro B h
  refine ⟨model B h,?_⟩
  rcases P B h with p|p|p
  · exact planar_small_leaf_no_bridge G cub tri plane p.1 (by omega)
  · exact six_two_port_no_bridges G cub tri p.2 p.1
  · exact singleton_no_bridges G p.2

theorem unrestricted_optimal_models (cub : ∀ a,G.degree a=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marked : ∀ e∈E,Marked G A e) (order : A.card=7+4*E.card+2*(E.card%2)) :
    (G.induce (A : Set V)).Connected ∧
    ∃ C : Cells G A E, (∀ B∈C.pieces,CellModel G Prisms.p0 B ∧ NoBridges (G.induce (B : Set V))) ∧
      C.pieces.countP (fun B=>decide (crossing G B=2))=E.card%2 := by
  obtain ⟨C,P,N⟩ := unrestricted_optimal_cells G cub tri one marked order
  have model (B) (m : B∈C.pieces) : CellModel G Prisms.p0 B := by
    apply explicit_cell_model G Prisms.p0 cub tri (c:=P B m)
    intro d size
    exact SevenBranch.normalize_seven (G.induce (B : Set V)) ((Fintype.card_coe B).trans size)
      (fun a b c=>tri a.val b.val c.val) (one_edge_degree_profile G cub d)
  refine ⟨C.glues (fun B h=>cell_connected G _ (model B h)),C,?_,N⟩
  intro B h
  refine ⟨model B h,?_⟩
  rcases P B h with p|p|p
  · exact triangle_free_small_leaf_no_bridge G cub tri p.1 (by omega)
  · exact six_two_port_no_bridges G cub tri p.2 p.1
  · exact singleton_no_bridges G p.2

#print axioms planar_optimal_models
#print axioms unrestricted_optimal_models
end CubicAttachment.BridgeWeight
