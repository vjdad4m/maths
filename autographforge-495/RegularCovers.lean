import MatchingTotal
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Regularity lets Hall's theorem pair any independent set with vertices
in its complement. This immediately builds an edge cover no larger than
any vertex cover, without assuming the graph is bipartite. -/
namespace RegularCovers
open Finset SimpleGraph MatchingTotal
open scoped Sym2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Independent (C : Finset V) : Prop := ∀ a∈C,∀ b∈C,¬G.Adj a b
def VertexCover (C : Finset V) : Prop := ∀ a b,G.Adj a b → a∈C ∨ b∈C
def EdgeCover (E : Family V) : Prop := E⊆edges G ∧ ∀ v,∃ e∈E,v∈e

private theorem edge_mem {a b : V} (e : G.Adj a b) : ({a,b}:Finset V)∈edges G :=
  mem_image.mpr ⟨s(a,b),G.mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

theorem regular_neighbor_injection {d : ℕ} (hd : 0<d) (hreg : ∀ a,G.degree a=d)
    (C : Finset V) : ∃ f : C→V, Function.Injective f ∧ ∀ x, G.Adj x.val (f x) := by
  classical
  let nbr (x : C) := G.neighborFinset x.val
  have hall (K : Finset C) : K.card≤(K.biUnion nbr).card := by
    let B := K.biUnion nbr
    let inc (a : C) (b : V) : ℕ := if G.Adj a.val b then 1 else 0
    have front (a : C) (ha : a∈K) : (∑ b∈B,inc a b)=d := by
      have e : B.filter (G.Adj a.val) = nbr a := by
        ext b
        rw [mem_filter,G.mem_neighborFinset]
        exact ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr h⟩,h⟩⟩
      change (∑ b∈B, if G.Adj a.val b then (1:ℕ) else 0)=d
      rw [← sum_filter,e,sum_const]
      simp [nbr,card_neighborFinset_eq_degree,hreg]
    have back (b : V) : (∑ a∈K,inc a b)≤d := by
      let S := K.filter (fun a : C=>G.Adj a.val b)
      have e : S.image Subtype.val ⊆ G.neighborFinset b := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (G.mem_neighborFinset _ _).mpr ((mem_filter.mp hx).2.symm)
      have lc := card_le_card e
      rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,hreg] at lc
      change (∑ a∈K, if G.Adj a.val b then (1:ℕ) else 0)≤d
      rw [← sum_filter]
      change (∑ _a∈S, (1:ℕ))≤d
      simpa [sum_const] using lc
    have H : K.card*d ≤ B.card*d := calc
      _ = ∑ _a∈K,d := by simp
      _ = ∑ a∈K,∑ b∈B,inc a b := sum_congr rfl fun a ha=>(front a ha).symm
      _ = ∑ b∈B,∑ a∈K,inc a b := sum_comm
      _ ≤ ∑ _b∈B,d := sum_le_sum fun b _=>back b
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right H hd
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  exact ⟨f,inj,fun x=>(G.mem_neighborFinset _ _).mp (hf x)⟩

omit [DecidableEq V] in
private theorem nbr_exists {d : ℕ} (hd : 0<d) (hreg : ∀ a,G.degree a=d) (a : V) :
    ∃ b,G.Adj a b := by
  have e : 0 < (G.neighborFinset a).card := by rw [card_neighborFinset_eq_degree,hreg]; exact hd
  obtain ⟨b,hb⟩ := card_pos.mp e
  exact ⟨b,(G.mem_neighborFinset a b).mp hb⟩

theorem cover_from_independent {d : ℕ} (hd : 0<d) (hreg : ∀ a,G.degree a=d)
    {C : Finset V} (hi : Independent G C) :
    ∃ E : Family V, EdgeCover G E ∧ E.card+C.card≤Fintype.card V := by
  classical
  obtain ⟨f,inj,hf⟩ := regular_neighbor_injection G hd hreg C
  let Y := (univ : Finset C).image f
  have dis : Disjoint C Y := by
    rw [Finset.disjoint_left]
    intro a ha haY
    obtain ⟨c,_,rfl⟩ := mem_image.mp haY
    exact hi c.val c.property _ ha (hf c)
  have cy : Y.card=C.card := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  let R := (univ : Finset V) \ (C∪Y)
  choose g hg using nbr_exists G hd hreg
  let M := (univ : Finset C).image (fun a => ({a.val,f a}:Finset V))
  let N := R.image (fun a=>({a,g a}:Finset V))
  have cardR : R.card+2*C.card=Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ (C∪Y))
    rw [card_union_of_disjoint dis,cy,card_univ] at h
    change R.card + (C.card+C.card)=_ at h
    omega
  have mc : M.card≤C.card := by
    have h : M.card ≤ (univ : Finset C).card := card_image_le
    simpa only [card_univ,Fintype.card_coe] using h
  have nc : N.card≤R.card := card_image_le
  have ec : (M∪N).card≤M.card+N.card := card_union_le _ _
  refine ⟨M∪N,⟨?_,?_⟩,by omega⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact edge_mem G (hf a)
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact edge_mem G (hg a)
  · intro a
    by_cases ha : a∈C∪Y
    · rcases mem_union.mp ha with h|h
      · let c : C := ⟨a,h⟩
        exact ⟨{c.val,f c},mem_union_left _
          (mem_image_of_mem _ (mem_univ c)),mem_insert_self _ _⟩
      · obtain ⟨c,_,rfl⟩ := mem_image.mp h
        exact ⟨{c.val,f c},mem_union_left _
          (mem_image_of_mem _ (mem_univ c)),mem_insert_of_mem (mem_singleton_self _)⟩
    · have hR : a∈R := mem_sdiff.mpr ⟨mem_univ _,ha⟩
      exact ⟨{a,g a},mem_union_right _ (mem_image_of_mem _ hR),mem_insert_self _ _⟩

theorem normalized_495 {d : ℕ} (hd : 0<d) (hreg : ∀ a,G.degree a=d)
    {C : Finset V} (hc : VertexCover G C) : ∃ E : Family V, EdgeCover G E ∧ E.card≤C.card := by
  let D := (univ : Finset V) \ C
  have I : Independent G D := by
    intro x hx y hy adj
    exact (hc x y adj).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  obtain ⟨E,hE,n⟩ := cover_from_independent G hd hreg I
  have h := card_sdiff_add_card_eq_card (subset_univ C)
  change D.card+C.card=(univ : Finset V).card at h
  rw [card_univ] at h
  exact ⟨E,hE,by omega⟩

omit [DecidableRel G.Adj] in
theorem bipartite_small_cover (bip : ∃ col : V→Bool,∀ {u v},G.Adj u v → col u≠col v) :
    ∃ C : Finset V, VertexCover G C ∧ 2*C.card≤Fintype.card V := by
  classical
  obtain ⟨col,h⟩ := bip
  let L : Finset V := univ.filter (fun v=>col v=false)
  let R : Finset V := univ.filter (fun v=>col v=true)
  have lc : VertexCover G L := by
    intro a b e
    simpa [L] using (show col a=false ∨ col b=false from by
      have ne := h e
      cases hc : col a <;> cases hd : col b <;> simp_all)
  have rc : VertexCover G R := by
    intro a b e
    simpa [R] using (show col a=true ∨ col b=true from by
      have ne := h e
      cases hc : col a <;> cases hd : col b <;> simp_all)
  have u : L∪R=univ := by
    ext x
    cases hc : col x <;> simp [L,R,hc]
  have dis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have e := (mem_filter.mp hx).2
    have f := (mem_filter.mp hy).2
    change col x=false at e
    change col x=true at f
    simp [e] at f
  have N := congrArg Finset.card u
  rw [card_union_of_disjoint dis,card_univ] at N
  by_cases le : L.card≤R.card
  · exact ⟨L,lc,by omega⟩
  · exact ⟨R,rc,by omega⟩

theorem cover_half_lower {d : ℕ} (hd : 0<d) (hreg : ∀ v,G.degree v=d)
    {C : Finset V} (hC : VertexCover G C) : Fintype.card V ≤ 2*C.card := by
  classical
  let D : Finset V := univ \ C
  obtain ⟨f,inj,hf⟩ := regular_neighbor_injection G hd hreg D
  let Y := (univ : Finset D).image f
  have sub : Y⊆C := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (hC a.val (f a) (hf a)).resolve_left (mem_sdiff.mp a.property).2
  have h := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at h
  have n := card_sdiff_add_card_eq_card (subset_univ C)
  change D.card+C.card=(univ : Finset V).card at n
  rw [card_univ] at n
  omega

#print axioms normalized_495
#print axioms bipartite_small_cover
#print axioms cover_half_lower
end RegularCovers
