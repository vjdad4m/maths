import GlobalBridgeMinimum
import K33SubdivisionParity

/-! The bridge-free base orders: 6 without planarity and 8 with planarity. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut ParitySegments
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem adjacent_pair [Nonempty V] (cub : ∀ x,G.degree x=3) : ∃ u v,G.Adj u v := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have s : (G.neighborFinset u).card=3 := (card_neighborFinset_eq_degree _ _).trans (cub u)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(G.neighborFinset u).card by omega)
  exact ⟨u,v,(G.mem_neighborFinset u v).mp hv⟩

private theorem disjoint_neighborhoods {u v : V} (uv : G.Adj u v)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact tri u v x uv ((G.mem_neighborFinset u x).mp hx) ((G.mem_neighborFinset v x).mp hy)

theorem cubic_triangle_free_min_order [Nonempty V] (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) : 6≤Fintype.card V := by
  obtain ⟨u,v,uv⟩ := adjacent_pair G cub
  have h := card_le_univ (G.neighborFinset u∪G.neighborFinset v)
  rw [card_union_of_disjoint (disjoint_neighborhoods G uv tri),card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree,cub,cub] at h
  exact h

private theorem complete_sides (A B : Finset V) (c : A∪B=univ) (b : B.card=3)
    (cub : ∀ x,G.degree x=3) (ind : ∀ x∈A,∀ y∈A,¬G.Adj x y) :
    ∀ x∈A,∀ y∈B,G.Adj x y := by
  intro x hx y hy
  have sub : G.neighborFinset x⊆B := by
    intro z hz
    have mem : z∈A∪B := c.symm ▸ mem_univ z
    rcases mem_union.mp mem with za|zb
    · exact (ind x hx z za ((G.mem_neighborFinset x z).mp hz)).elim
    · exact zb
  have eq := eq_of_subset_of_card_le sub (by rw [b,card_neighborFinset_eq_degree,cub])
  exact (G.mem_neighborFinset x y).mp (eq.symm ▸ hy)

/-- Any six-vertex cubic triangle-free graph is complete bipartite on two triples. -/
theorem six_is_complete_bipartite [Nonempty V] (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) (n : Fintype.card V=6) :
    ∃ A B : Finset V,A.card=3 ∧ B.card=3 ∧ Disjoint A B ∧ A∪B=univ ∧
      (∀ x∈A,∀ y∈A,¬G.Adj x y) ∧ (∀ x∈B,∀ y∈B,¬G.Adj x y) ∧
      (∀ x∈A,∀ y∈B,G.Adj x y) := by
  obtain ⟨u,v,uv⟩ := adjacent_pair G cub
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have a : A.card=3 := (card_neighborFinset_eq_degree _ _).trans (cub u)
  have b : B.card=3 := (card_neighborFinset_eq_degree _ _).trans (cub v)
  have dis : Disjoint A B := disjoint_neighborhoods G uv tri
  have su : (A∪B).card=6 := by rw [card_union_of_disjoint dis,a,b]
  have univEq : A∪B=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,n,su])
  have ind (w : V) : ∀ x∈G.neighborFinset w,∀ y∈G.neighborFinset w,¬G.Adj x y :=
    fun x hx y hy=>tri w x y ((G.mem_neighborFinset w x).mp hx) ((G.mem_neighborFinset w y).mp hy)
  exact ⟨A,B,a,b,dis,univEq,ind u,ind v,complete_sides G A B univEq b cub (ind u)⟩

private noncomputable def direct_k33 (A B : Finset V)
    (a : A.card=3) (b : B.card=3) (d : Disjoint A B)
    (cross : ∀ x∈A,∀ y∈B,G.Adj x y) : K33Subdivision G := by
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans a)).symm
  let r := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans b)).symm
  have leftInj : Function.Injective (fun i=>(l i).val) := Subtype.val_injective.comp l.injective
  have rightInj : Function.Injective (fun i=>(r i).val) := Subtype.val_injective.comp r.injective
  have dis (i j) : (l i).val≠(r j).val := fun eq=>Finset.disjoint_left.mp d
    (l i).prop (eq.symm ▸ (r j).prop)
  refine ⟨(fun i=>(l i).val),(fun j=>(r j).val),rightInj,
    (fun i j=>[(l i).val,(r j).val]),(fun _ _=>rfl),(fun _ _=>rfl),?_,?_⟩
  · intro i j e he
    have eq : e=((l i).val,(r j).val) := by simpa [segments] using he
    rw [eq]
    exact cross _ (l i).prop _ (r j).prop
  · intro i j k p ik jp e he f hf
    have eq : e=((l i).val,(r j).val) := by simpa [segments] using he
    have fq : f=((l k).val,(r p).val) := by simpa [segments] using hf
    rw [eq,fq]
    exact ⟨fun q=>ik (leftInj q),dis i p,(dis k j).symm,fun q=>jp (rightInj q)⟩

theorem cubic_triangle_free_planar_min_order [Nonempty V] (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) : 8≤Fintype.card V := by
  have l := cubic_triangle_free_min_order G cub tri
  have h := crossing_parity G cub (univ : Finset V)
  have c : crossing G (univ : Finset V)=0 := by simp [crossing,boundary]
  rw [c,card_univ] at h
  by_contra! small
  have eq : Fintype.card V=6 := by omega
  obtain ⟨A,B,a,b,dis,_,_,_,cross⟩ := six_is_complete_bipartite G cub tri eq
  exact (direct_k33 G A B a b dis cross).no_drawing plane

#print axioms cubic_triangle_free_min_order
#print axioms cubic_triangle_free_planar_min_order
end CubicAttachment.BridgeWeight
