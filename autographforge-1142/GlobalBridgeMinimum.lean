import BridgeAmbientBounds
import ForkBridgeCertificates

/-! Minimum order in terms of the number of bridges of the whole graph. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut ThreeCell
open scoped Sym2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def GlobalMarked (e : Sym2 V) : Prop :=
  ∃ u v,G.Adj u v ∧ G.IsBridge s(u,v) ∧ s(u,v)=e

theorem global_to_univ {e : Sym2 V} (h : GlobalMarked G e) : Marked G univ e := by
  obtain ⟨u,v,uv,br,rfl⟩ := h
  let A : Finset V := univ
  let x : (A : Set V) := ⟨u,mem_univ u⟩
  let y : (A : Set V) := ⟨v,mem_univ v⟩
  refine ⟨x,y,uv,?_,rfl⟩
  rw [isBridge_iff] at br ⊢
  let j : ((G.induce (A : Set V)).deleteEdges {s(x,y)}) →g G.deleteEdges {s(u,v)} :=
    ⟨Subtype.val,by
      intro a b p
      obtain ⟨ad,ne⟩ := deleteEdges_adj.mp p
      refine deleteEdges_adj.mpr ⟨ad,?_⟩
      intro inside
      apply ne
      exact Set.mem_singleton_iff.mpr ((Sym2.map.injective Subtype.val_injective)
        (Set.mem_singleton_iff.mp inside))⟩
  intro r
  exact br (r.map j)

private theorem crossing_univ : crossing G (univ : Finset V)=0 := by
  rw [crossing_nlinks]
  simp [ThreeCell.links]

/-- A nonempty global bridge family can be partitioned around any one of its
bridges into two families inside one-exit regions. -/
theorem split_global {E : Finset (Sym2 V)} (has : E.Nonempty)
    (m : ∀ e∈E,GlobalMarked G e) :
    ∃ A : Finset V,∃ L R : Finset (Sym2 V),crossing G A=1 ∧ crossing G (univ\A)=1 ∧
      L.card+R.card+1=E.card ∧ (∀ e∈L,Marked G A e) ∧ (∀ e∈R,Marked G (univ\A) e) := by
  obtain ⟨e,he⟩ := has
  have H : ∀ f∈E,Marked G univ f := fun f hf=>global_to_univ G (m f hf)
  obtain ⟨u,v,uv,br,rfl⟩ := H e he
  obtain ⟨S⟩ := split G uv br
  obtain ⟨pl,pr,ps⟩ := crossing_split G S
  rw [crossing_univ G] at ps
  obtain ⟨L,R,c,l,r⟩ := divide_marked G S H he
  exact ⟨S.left,L,R,by omega,by omega,c,l,r⟩

theorem global_planar_min (cub : ∀ v,G.degree v=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {E : Finset (Sym2 V)} {k : ℕ} (c : E.card=k+1)
    (m : ∀ e∈E,GlobalMarked G e) : 18+5*k+k%2≤Fintype.card V := by
  obtain ⟨A,L,R,d,e,s,l,r⟩ := split_global G (card_pos.mp (by omega)) m
  have lp := planar_min_vertices G cub tri plane d l
  have rp := planar_min_vertices G cub tri plane e r
  have total := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at total
  omega

theorem global_unrestricted_min (cub : ∀ v,G.degree v=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {E : Finset (Sym2 V)} {k : ℕ} (c : E.card=k+1)
    (m : ∀ e∈E,GlobalMarked G e) : 14+4*k+2*(k%2)≤Fintype.card V := by
  obtain ⟨A,L,R,d,e,s,l,r⟩ := split_global G (card_pos.mp (by omega)) m
  have lp := unrestricted_min_vertices G cub tri d l
  have rp := unrestricted_min_vertices G cub tri e r
  have total := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at total
  omega

private theorem bridge_from_partition {S : Finset V} {u v : V} (uS : u∈S) (vS : v∉S)
    (only : ∀ a∈S,∀ b∉S,G.Adj a b→a=u∧b=v) : G.IsBridge s(u,v) := by
  apply BranchAssembly.cut_isBridge (fun x=>decide (x∈S))
  · simp [uS,vS]
  · intro a b ad n
    by_cases aS : a∈S <;> by_cases bS : b∈S
    · exact (n (by simp [aS,bS])).elim
    · obtain ⟨rfl,rfl⟩ := only a aS b bS ad
      rfl
    · obtain ⟨rfl,rfl⟩ := only b bS a aS ad.symm
      exact Sym2.eq_swap
    · exact (n (by simp [aS,bS])).elim

/-- On a one-exit region, passing through the rest of the graph cannot bypass an internal bridge. -/
theorem internal_bridge_is_global {A : Finset V} (one : crossing G A=1) {e : Sym2 V}
    (h : Marked G A e) : GlobalMarked G e := by
  obtain ⟨u,v,uv,br,rfl⟩ := h
  obtain ⟨S⟩ := split G uv br
  obtain ⟨p,pA,q,qA,pq,_,outer⟩ := single_crossing_is_bridge G one
  refine ⟨u.val,v.val,uv,?_,rfl⟩
  by_cases pLeft : p∈S.left
  · rw [Sym2.eq_swap]
    apply bridge_from_partition G S.yRight (fun h=>(mem_sdiff.mp h).2 S.xLeft)
    intro a ha b hb adj
    have bA : b∈A := by
      by_contra no
      have eq := (outer a (mem_sdiff.mp ha).1 b no adj).1
      exact (mem_sdiff.mp ha).2 (eq.symm ▸ pLeft)
    have bL : b∈S.left := by by_contra no; exact hb (mem_sdiff.mpr ⟨bA,no⟩)
    exact (and_comm.mp (S.uniqueCross b bL a ha adj.symm))
  · apply bridge_from_partition G S.xLeft (mem_sdiff.mp S.yRight).2
    intro a ha b hb adj
    have bA : b∈A := by
      by_contra no
      have eq := (outer a (S.sub ha) b no adj).1
      exact pLeft (eq ▸ ha)
    exact S.uniqueCross a ha b (mem_sdiff.mpr ⟨bA,hb⟩) adj

theorem extend_one_exit_marks {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) :
    ∃ F : Finset (Sym2 V),F.card=E.card+1 ∧ ∀ e∈F,GlobalMarked G e := by
  obtain ⟨u,hu,v,hv,uv,br,_⟩ := single_crossing_is_bridge G one
  have new : s(u,v)∉E := by
    intro h
    obtain ⟨a,b,_,_,eq⟩ := marks _ h
    exact hv ((inside_pair.mp ⟨a.val,a.prop,b.val,b.prop,eq⟩).2)
  refine ⟨insert s(u,v) E,card_insert_of_notMem new,?_⟩
  intro e h
  rcases mem_insert.mp h with rfl|h
  · exact ⟨u,v,uv,br,rfl⟩
  · exact internal_bridge_is_global G one (marks e h)

#print axioms internal_bridge_is_global
#print axioms global_planar_min
#print axioms global_unrestricted_min
end CubicAttachment.BridgeWeight
