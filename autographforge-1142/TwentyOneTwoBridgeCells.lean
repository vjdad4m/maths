import BridgeCellComponents
import CutTriples
import ElevenComplete
import ElevenWitnessModels

/-! At order 21 and with two marked bridges, only two cell profiles are possible. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut CubicExtremalCut
open scoped Sym2
set_option maxHeartbeats 6000000

private def tPorts : Fin 4→ℕ := ![1,1,2,3]
private def tSize : Fin 4→ℕ := ![9,11,6,1]
private def shuf : Fin 6→Fin 3→Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

private theorem tag_perms : ∀ a b c : Fin 4,
    tPorts a+tPorts b+tPorts c=5 → tSize a+tSize b+tSize c=21 →
    ∃ i : Fin 6,
      let f : Fin 3→Fin 4 := ![a,b,c]
      ((f (shuf i 0)=0 ∧ f (shuf i 1)=2 ∧ f (shuf i 2)=2) ∨
       (f (shuf i 0)=0 ∧ f (shuf i 1)=1 ∧ f (shuf i 2)=3)) := by
  decide +kernel

private theorem list_shuf {T : Type*} (a b c : T) (i : Fin 6) :
    let f : Fin 3→T := ![a,b,c]
    [a,b,c].Perm [f (shuf i 0),f (shuf i 1),f (shuf i 2)] := by
  fin_cases i
  · exact .refl _
  · exact .cons a (.swap _ _ _)
  · exact .swap _ _ _
  · exact List.Perm.trans (l₂:=[b,a,c]) (.swap _ _ _) (.cons b (.swap _ _ _))
  · exact List.Perm.trans (l₂:=[a,c,b]) (.cons a (.swap _ _ _)) (.swap _ _ _)
  · exact List.Perm.trans (l₂:=[c,a,b])
      (List.Perm.trans (l₂:=[a,c,b]) (.cons a (.swap _ _ _)) (.swap _ _ _))
      (.cons c (.swap _ _ _))

private theorem list_three {T : Type*} {l : List T} (h : l.length=3) :
    ∃ a b c : T,l=[a,b,c] := by
  rcases l with _|⟨a,l⟩
  · simp at h
  rcases l with _|⟨b,l⟩
  · simp at h
  rcases l with _|⟨c,l⟩
  · simp at h
  have e : l=[] := by simpa using h
  exact ⟨a,b,c,by rw [e]⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def CellTag (m : Fin 4) (B : Finset V) : Prop :=
  crossing G B=tPorts m ∧ B.card=tSize m

private theorem tag_of_cell (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {B : Finset V} (has : B.Nonempty) (pos : 0<crossing G B)
    (lo : 13≤B.card+4*crossing G B) (hi : B.card+4*crossing G B≤15) :
    ∃ m : Fin 4, CellTag G m B := by
  have c := card_pos.mpr has
  have p := crossing_parity G cub B
  by_cases one : crossing G B=1
  · by_cases s : B.card=9
    · exact ⟨0,one,s⟩
    · exact ⟨1,one,by change B.card=11; omega⟩
  · by_cases two : crossing G B=2
    · have a := two_exits_needs_six G cub tri has two
      exact ⟨2,two,by change B.card=6; omega⟩
    · have three : crossing G B=3 := by omega
      have notThree : B.card≠3 := fun sz=>by
        have e := triple_boundary_five G cub tri sz
        omega
      exact ⟨3,three,by change B.card=1; omega⟩

theorem twenty_one_two_bridge_cells (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) (size : A.card=21) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (two : E.card=2) :
    ∃ C : Cells G A E,∃ a b c : Finset V,C.pieces.Perm [a,b,c] ∧
      ((CellTag G 0 a ∧ CellTag G 2 b ∧ CellTag G 2 c) ∨
       (CellTag G 0 a ∧ CellTag G 1 b ∧ CellTag G 3 c)) := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨C⟩ := split_cells G hA (by omega) marks
  obtain ⟨a,b,c,list⟩ := list_three (l:=C.pieces) (by rw [C.length_eq,two])
  have port : crossing G a+crossing G b+crossing G c=5 := by
    have e := C.port_sum
    rw [list,one,two] at e
    simpa [Nat.add_assoc] using e
  have sizes : a.card+b.card+c.card=21 := by
    have e := C.size_sum
    rw [list,size] at e
    simpa [Nat.add_assoc] using e
  have bounds (B) (mem : B∈[a,b,c]) : B.Nonempty ∧ 0<crossing G B ∧ 13≤B.card+4*crossing G B := by
    have h := C.positive B (list.symm ▸ mem)
    exact ⟨h.1,h.2,planar_port_weight G cub tri plane h.1 h.2⟩
  obtain ⟨ae,ap,al⟩ := bounds a (by simp)
  obtain ⟨be,bp,bl⟩ := bounds b (by simp)
  obtain ⟨ce,cp,cl⟩ := bounds c (by simp)
  obtain ⟨i,ai⟩ := tag_of_cell G cub tri ae ap al (by omega)
  obtain ⟨j,bj⟩ := tag_of_cell G cub tri be bp bl (by omega)
  obtain ⟨k,ck⟩ := tag_of_cell G cub tri ce cp cl (by omega)
  have tp : tPorts i+tPorts j+tPorts k=5 := by rw [←ai.1,←bj.1,←ck.1]; exact port
  have ts : tSize i+tSize j+tSize k=21 := by rw [←ai.2,←bj.2,←ck.2]; exact sizes
  obtain ⟨r,sorted⟩ := tag_perms i j k tp ts
  let f : Fin 3→Fin 4 := ![i,j,k]
  let g : Fin 3→Finset V := ![a,b,c]
  have link (v : Fin 3) : CellTag G (f v) (g v) := by fin_cases v <;> first | exact ai | exact bj | exact ck
  refine ⟨C,g (shuf r 0),g (shuf r 1),g (shuf r 2),?_,?_⟩
  · rw [list]
    exact list_shuf a b c r
  · rcases sorted with u|u
    · exact Or.inl ⟨u.1 ▸ link _,u.2.1 ▸ link _,u.2.2 ▸ link _⟩
    · exact Or.inr ⟨u.1 ▸ link _,u.2.1 ▸ link _,u.2.2 ▸ link _⟩

/-- The three bridge-deletion components have their full graph models, not just orders. -/
def CellShape (m : Fin 4) (B : Finset V) : Prop :=
  match m.val with
  | 0 => Nonempty (G.induce (B : Set V) ≃g Prisms.p1.G)
  | 1 => ∃ i : ElevenPort.Model,ElevenPort.Distinguished i ∧
      Nonempty (G.induce (B : Set V) ≃g ElevenPort.model i)
  | 2 => Nonempty (G.induce (B : Set V) ≃g SixTwoExit.model 62)
  | _ => B.card=1

private theorem eleven_connected (m : ElevenPort.Model) (h : ElevenPort.Distinguished m) :
    (ElevenPort.model m).Connected := by
  have eq : ∃ i : ElevenWitnessPort.Model,ElevenPort.model m=ElevenWitnessPort.model i := by
    rcases h with rfl|rfl|rfl
    · exact ⟨0,by ext a b; rfl⟩
    · exact ⟨1,by ext a b; rfl⟩
    · exact ⟨2,by ext a b; rfl⟩
  obtain ⟨i,e⟩ := eq
  exact e ▸ ElevenWitnessPort.model_connected i

private theorem cell_tag_shape (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : Fin 4} {B : Finset V} (h : CellTag G m B) :
    CellShape G m B ∧ (G.induce (B : Set V)).Connected ∧ NoBridges (G.induce (B : Set V)) := by
  fin_cases m
  · have e : CellShape G 0 B := NinePort.nine_planar_cube (G.induce (B : Set V))
        ((Fintype.card_coe B).trans h.2) (one_edge_degree_profile G cub h.1)
        (fun a b c=>tri a.val b.val c.val)
        (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (B : Set V)))
    have s : B.card=9 := h.2
    exact ⟨e,cell_connected G Prisms.p1 (Or.inl ⟨h.1,e⟩),
      planar_small_leaf_no_bridge G cub tri plane h.1 (by omega)⟩
  · obtain ⟨i,tag,⟨f⟩⟩ := ElevenPort.eleven_piece_on_single_edge G cub tri plane h.2 h.1
    have s : B.card=11 := h.2
    exact ⟨⟨i,tag,⟨f⟩⟩,f.connected_iff.mpr (eleven_connected i tag),
      planar_small_leaf_no_bridge G cub tri plane h.1 (by omega)⟩
  · obtain ⟨f⟩ := SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri h.2 h.1
    exact ⟨⟨f⟩,f.connected_iff.mpr six_model_connected,six_two_port_no_bridges G cub tri h.2 h.1⟩
  · have s : B.card=1 := h.2
    have q : CellModel G Prisms.p1 B := Or.inr (Or.inr ⟨h.1,s⟩)
    refine ⟨s,cell_connected G _ q,?_⟩
    intro u v uv _
    obtain ⟨x,rfl⟩ := card_eq_one.mp s
    have eq : u=v := Subtype.ext ((mem_singleton.mp u.prop).trans (mem_singleton.mp v.prop).symm)
    exact uv.ne eq

theorem twenty_one_two_bridge_decomposition (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) (size : A.card=21) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (two : E.card=2) :
    (G.induce (A : Set V)).Connected ∧ (∀ e,Marked G A e ↔ e∈E) ∧
    ∃ a b c : Finset V,
      (∀ x y : (A : Set V), (erasedInside G A E).Reachable x y ↔
        (x.val∈a ∧ y.val∈a) ∨ (x.val∈b ∧ y.val∈b) ∨ (x.val∈c ∧ y.val∈c)) ∧
      ((CellTag G 0 a ∧ CellShape G 0 a) ∧
       (((CellTag G 2 b ∧ CellShape G 2 b) ∧ (CellTag G 2 c ∧ CellShape G 2 c)) ∨
        ((CellTag G 1 b ∧ CellShape G 1 b) ∧ (CellTag G 3 c ∧ CellShape G 3 c)))) := by
  obtain ⟨C,a,b,c,per,kinds⟩ := twenty_one_two_bridge_cells G cub tri plane one size marks two
  have known (B : Finset V) (mem : B∈C.pieces) : (G.induce (B : Set V)).Connected ∧
      NoBridges (G.induce (B : Set V)) := by
    rcases (show B=a ∨ B=b ∨ B=c by simpa using per.mem_iff.mp mem) with rfl|rfl|rfl
    · exact (cell_tag_shape G cub tri plane (kinds.elim And.left And.left)).2
    · rcases kinds with k|k
      · exact (cell_tag_shape G cub tri plane k.2.1).2
      · exact (cell_tag_shape G cub tri plane k.2.1).2
    · rcases kinds with k|k
      · exact (cell_tag_shape G cub tri plane k.2.2).2
      · exact (cell_tag_shape G cub tri plane k.2.2).2
  refine ⟨C.glues (fun B h=>(known B h).1),?_,a,b,c,?_,?_⟩
  · intro e
    refine ⟨fun m=>?_,marks e⟩
    by_contra out
    have lg := planar_min_vertices G cub tri plane one (E:=insert e E)
      (fun f hf=>(mem_insert.mp hf).elim (fun z=>z.symm ▸ m) (marks f))
    rw [card_insert_of_notMem out,two,size] at lg
    omega
  · intro x y
    rw [reachable_in_cells G C marks (fun B m=>(known B m).1) (fun B m=>(known B m).2)]
    constructor
    · rintro ⟨B,h,xB,yB⟩
      rcases (show B=a ∨ B=b ∨ B=c by simpa using per.mem_iff.mp h) with rfl|rfl|rfl
      · exact Or.inl ⟨xB,yB⟩
      · exact Or.inr (Or.inl ⟨xB,yB⟩)
      · exact Or.inr (Or.inr ⟨xB,yB⟩)
    · rintro (h|h|h)
      · exact ⟨a,per.mem_iff.mpr (by simp),h⟩
      · exact ⟨b,per.mem_iff.mpr (by simp),h⟩
      · exact ⟨c,per.mem_iff.mpr (by simp),h⟩
  · have ca := kinds.elim And.left And.left
    refine ⟨⟨ca,(cell_tag_shape G cub tri plane ca).1⟩,?_⟩
    rcases kinds with p|p <;> obtain ⟨_,hb,hc⟩ := p
    · exact Or.inl ⟨⟨hb,(cell_tag_shape G cub tri plane hb).1⟩,hc,(cell_tag_shape G cub tri plane hc).1⟩
    · exact Or.inr ⟨⟨hb,(cell_tag_shape G cub tri plane hb).1⟩,hc,(cell_tag_shape G cub tri plane hc).1⟩

#print axioms twenty_one_two_bridge_cells
#print axioms twenty_one_two_bridge_decomposition
end CubicAttachment.BridgeWeight
