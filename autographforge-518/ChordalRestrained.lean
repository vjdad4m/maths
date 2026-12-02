import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Any independent dominating set is restrained on a chordal Eulerian graph.
We use two independent structural facts: even degrees exclude bridges; in
a chordal graph a nonbridge edge belongs to a triangle. -/
namespace ChordalRestrained
open Finset SimpleGraph
open scoped Sym2
variable {V : Type*} {G : SimpleGraph V}

def Chordal (G : SimpleGraph V) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.IsChordless → p.length ≤ 3

private theorem cycle_adj_indices {n : ℕ} (hn : 3≤n) {a b : Fin n} :
    (cycleGraph n).Adj a b ↔
      a.val+1=b.val ∨ b.val+1=a.val ∨
      (a.val=0 ∧ b.val+1=n) ∨ (b.val=0 ∧ a.val+1=n) := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy a.val b.val with h|h|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have := a.isLt
    have := b.isLt
    omega
  · have eq := Fin.ext h
    subst b
    let _ : NeZero n := ⟨by omega⟩
    rw [sub_self]
    simp only [Fin.val_zero]
    omega
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have := a.isLt
    have := b.isLt
    omega

private theorem eq_pair_iff {a b u v : V} :
    s(a,b) = s(u,v) ↔ (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  rw [Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u,v))]
  simp [Prod.ext_iff]

/-- A chordless cycle embeds as an induced cycle on its actual support. -/
def induced_cycle {u : V} {p : G.Walk u u} (hp : p.IsCycle) (hc : p.IsChordless) :
    cycleGraph p.length ↪g G := by
  have I (a b : ℕ) (ha : a < p.length) (hb : b < p.length)
      (e : p.getVert a=p.getVert b) : a=b :=
    hp.getVert_injOn' (by exact show a≤p.length-1 by omega)
      (by exact show b≤p.length-1 by omega) e
  refine ⟨⟨fun i => p.getVert i.val,fun a b e=>Fin.ext (I _ _ a.isLt b.isLt e)⟩,?_⟩
  intro a b
  change G.Adj (p.getVert a.val) (p.getVert b.val) ↔ (cycleGraph p.length).Adj a b
  rw [cycle_adj_indices hp.three_le_length]
  have hp0 : 0 < p.length := by have := hp.three_le_length; omega
  constructor
  · intro e
    have m := hc.mem_edges (p.getVert_mem_support a.val) (p.getVert_mem_support b.val) e
    obtain ⟨i,hi,he⟩ := p.mk_mem_edges_iff_exists.mp m
    by_cases h : i+1=p.length
    · have h₀ : p.getVert (i+1)=p.getVert 0 := by
        rw [h,p.getVert_length,p.getVert_zero]
      rw [h₀,eq_pair_iff] at he
      rcases he with ⟨E,F⟩|⟨E,F⟩
      · exact Or.inr (Or.inr (Or.inr ⟨I _ _ b.isLt hp0 F.symm,by rw [← I _ _ hi a.isLt E]; exact h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨I _ _ a.isLt hp0 F.symm,by rw [← I _ _ hi b.isLt E]; exact h⟩))
    · have hi' : i+1<p.length := by omega
      rw [eq_pair_iff] at he
      rcases he with ⟨E,F⟩|⟨E,F⟩
      · exact Or.inl (by rw [← I _ _ hi a.isLt E,← I _ _ hi' b.isLt F])
      · exact Or.inr (Or.inl (by rw [← I _ _ hi b.isLt E,← I _ _ hi' a.isLt F]))
  · rintro (e|e|⟨e,f⟩|⟨e,f⟩)
    · rw [← e]
      exact p.adj_getVert_succ a.isLt
    · rw [← e]
      exact (p.adj_getVert_succ b.isLt).symm
    · have h : p.getVert a.val = p.getVert (b.val+1) := by
        rw [e,f,p.getVert_zero,p.getVert_length]
      rw [h]
      exact (p.adj_getVert_succ b.isLt).symm
    · have h : p.getVert b.val = p.getVert (a.val+1) := by
        rw [e,f,p.getVert_zero,p.getVert_length]
      rw [h]
      exact p.adj_getVert_succ a.isLt

theorem chordal_of_no_induced (h : ∀ n : ℕ, IsEmpty (cycleGraph (n+4) ↪g G)) :
    Chordal G := by
  intro u p hp hc
  by_contra hb
  have n : p.length-4+4=p.length := by omega
  exact (h (p.length-4)).false (n.symm ▸ induced_cycle hp hc)

/-- Shortest walks cannot have shortcut edges between nonconsecutive indices. -/
private theorem short_no_skip {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hp : p.length=H.dist u v) {i j : ℕ}
    (hij : i<j) (hj : j≤p.length) (e : H.Adj (p.getVert i) (p.getVert j)) : j=i+1 := by
  let w := (p.take i).append (Walk.cons e (p.drop j))
  have b := H.dist_le w
  simp only [← hp,show w=(p.take i).append (Walk.cons e (p.drop j)) by rfl,
    Walk.length_append,Walk.take_length,Walk.length_cons,Walk.drop_length] at b
  omega

theorem triangle_of_nonbridge (hc : Chordal G) {u v : V}
    (e : G.Adj u v) (hb : ¬G.IsBridge s(u,v)) : ∃ w, G.Adj u w ∧ G.Adj v w := by
  classical
  let H := G.deleteEdges {s(u,v)}
  have hr : H.Reachable v u := (not_not.mp hb).symm
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  let L : H≤G := deleteEdges_le _
  let q := p.mapLe L
  let c := Walk.cons e q
  have nE : s(u,v) ∉ q.edges := by
    intro he
    have hh : s(u,v) ∈ p.edges := by simpa [q,Walk.edges_mapLe_eq_edges] using he
    have hh' := p.edges_subset_edgeSet hh
    simp [H,edgeSet_deleteEdges] at hh'
  have path : q.IsPath := (p.isPath_of_length_eq_dist hp).mapLe L
  have cyc : c.IsCycle := (Walk.cons_isCycle_iff q e).mpr ⟨path,nE⟩
  have chordless : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb' eab
    by_cases close : s(a,b)=s(u,v)
    · rw [close]
      exact List.Mem.head _
    have ha' (x : V) (hx : x∈c.support) : x∈p.support := by
      change x∈u::q.support at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact p.end_mem_support
      · simpa [q,Walk.support_mapLe_eq_support] using hx
    obtain ⟨i,hia,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (ha' a ha)
    obtain ⟨j,hjb,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (ha' b hb')
    have hab : H.Adj a b := deleteEdges_adj.mpr ⟨eab,by simpa using close⟩
    have pair (i j : ℕ) (hij : i<j) (hj : j≤p.length)
        (e : H.Adj (p.getVert i) (p.getVert j)) :
        s(p.getVert i,p.getVert j)∈p.edges := by
      have eq := short_no_skip p hp hij hj e
      exact (p.mk_mem_edges_iff_exists).mpr ⟨i,by omega,by rw [eq]⟩
    have hne : i≠j := fun e => eab.ne (hia.symm.trans (e ▸ hjb))
    have hed : s(a,b)∈p.edges := by
      rcases lt_or_gt_of_ne hne with lt|lt
      · exact hia ▸ hjb ▸ pair i j lt hj (hia.symm ▸ hjb.symm ▸ hab)
      · have d : s(b,a)∈p.edges := hjb ▸ hia ▸ pair j i lt hi (hjb.symm ▸ hia.symm ▸ hab.symm)
        simpa [Sym2.eq_swap] using d
    apply List.mem_cons_of_mem _
    change s(a,b) ∈ (p.mapLe L).edges
    rw [Walk.edges_mapLe_eq_edges]
    exact hed
  have short := hc u c cyc chordless
  have long := cyc.three_le_length
  have pl : p.length=2 := by simpa [c,q,Walk.length_cons,Walk.length_mapLe] using
    (show c.length=3 by omega)
  have h₀ := p.adj_getVert_succ (i:=0) (by omega)
  have h₁ := p.adj_getVert_succ (i:=1) (by omega)
  rw [p.getVert_zero] at h₀
  have h2 : p.getVert 2 = u := by rw [← pl,p.getVert_length]
  have h₁' : H.Adj (p.getVert 1) u := by
    simpa only [show 1+1=2 by decide,h2] using h₁
  exact ⟨p.getVert 1,L h₁'.symm,L h₀⟩


theorem no_bridge_of_even [Fintype V] [DecidableRel G.Adj]
    (he : ∀ a, Even (G.degree a)) {u v : V} (e : G.Adj u v) : ¬G.IsBridge s(u,v) := by
  classical
  intro hb
  let H := G.deleteEdges {s(u,v)}
  let R (a : V) := H.Reachable u a
  let Q : SimpleGraph V :=
    { Adj := fun a b => R a ∧ R b ∧ H.Adj a b
      symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h.2.2⟩ }
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : DecidableRel Q.Adj := Classical.decRel _
  have ru : R u := Reachable.rfl
  have rv : ¬R v := hb
  have qa {a : V} (ra : R a) : Q.neighborFinset a = H.neighborFinset a := by
    ext x
    rw [Q.mem_neighborFinset,H.mem_neighborFinset]
    change (R a ∧ R x ∧ H.Adj a x) ↔ H.Adj a x
    exact ⟨fun h=>h.2.2,fun hx=>⟨ra,ra.trans hx.reachable,hx⟩⟩
  have qz {a : V} (ra : ¬R a) : Q.neighborFinset a = ∅ := by
    ext x
    rw [Q.mem_neighborFinset]
    exact ⟨fun hx=>False.elim (ra hx.1),fun hx=>False.elim (notMem_empty _ hx)⟩
  have hu : H.neighborFinset u = (G.neighborFinset u).erase v := by
    ext x
    rw [H.mem_neighborFinset,mem_erase,G.mem_neighborFinset]
    change (G.deleteEdges {s(u,v)}).Adj u x ↔ x≠v ∧ G.Adj u x
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,eq_pair_iff]
    grind [e.ne]
  have qa' {a : V} (au : a≠u) (av : a≠v) : H.neighborFinset a = G.neighborFinset a := by
    ext x
    rw [H.mem_neighborFinset,G.mem_neighborFinset]
    change (G.deleteEdges {s(u,v)}).Adj a x ↔ G.Adj a x
    rw [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,eq_pair_iff]
    tauto
  have qOdd : Odd (Q.degree u) := by
    rw [← card_neighborFinset_eq_degree,qa ru,hu,
      card_erase_of_mem ((G.mem_neighborFinset u v).mpr e),card_neighborFinset_eq_degree]
    have hp : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v,(G.mem_neighborFinset u v).mpr e⟩
    obtain ⟨k,hk⟩ := he u
    exact ⟨k-1,by omega⟩
  have qEven (a : V) (ne : a≠u) : Even (Q.degree a) := by
    by_cases h : R a
    · have hne : a≠v := fun eq => rv (eq ▸ h)
      rw [← card_neighborFinset_eq_degree,qa h,qa' ne hne,card_neighborFinset_eq_degree]
      exact he a
    · rw [← card_neighborFinset_eq_degree,qz h,card_empty]
      exact Even.zero
  have only : (univ.filter (fun a : V => Odd (Q.degree a)))={u} := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun ho => by
      by_contra hn
      exact (Nat.not_even_iff_odd.mpr ho) (qEven a hn),fun h=>h ▸ qOdd⟩
  have bad := Q.even_card_odd_degree_vertices
  rw [only,card_singleton] at bad
  exact (by decide : ¬Even (1:ℕ)) bad

def Independent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u∈S,∀ v∈S,¬G.Adj u v
def Dominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u∉S, ∃ v∈S,G.Adj u v
def Restrained (G : SimpleGraph V) (S : Finset V) : Prop :=
  Dominates G S ∧ ∀ u∉S, ∃ v∉S,G.Adj u v

/-- Only triangle coverage of nonisolated vertices is needed. -/
theorem restrained_of_triangles
    (triangles : ∀ u, (∃ v,G.Adj u v) → ∃ v w,G.Adj u v ∧ G.Adj u w ∧ G.Adj v w)
    {S : Finset V} (hI : Independent G S) (hD : Dominates G S) : Restrained G S := by
  classical
  refine ⟨hD,?_⟩
  intro u hu
  obtain ⟨v,hv,he⟩ := hD u hu
  obtain ⟨x,y,hx,hy,exy⟩ := triangles u ⟨v,he⟩
  by_cases a : x∈S
  · exact ⟨y,fun b=>hI x a y b exy,hy⟩
  · exact ⟨x,a,hx⟩

theorem normalized_518 [Fintype V] [DecidableRel G.Adj]
    (hc : Chordal G) (he : ∀ v, Even (G.degree v))
    {S : Finset V} (hI : Independent G S) (hD : Dominates G S) : Restrained G S := by
  apply restrained_of_triangles _ hI hD
  rintro u ⟨v,e⟩
  obtain ⟨w,eu,ev⟩ := triangle_of_nonbridge hc e (no_bridge_of_even he e)
  exact ⟨v,w,e,eu,ev⟩


def Outside (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := a∉S ∧ b∉S ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun u h=>G.loopless.irrefl u h.2.2⟩

/-- Pairwise reachability permits an empty outside, as in the catalogued
convention; it also permits a singleton outside. -/
def Outer (G : SimpleGraph V) (S : Finset V) : Prop :=
  Dominates G S ∧ ∀ u∉S, ∀ v∉S, (Outside G S).Reachable u v

private theorem next_of_outside {S : Finset V} {u v : V}
    (p : (Outside G S).Reachable u v) (e : u≠v) : ∃ w∉S, G.Adj u w := by
  obtain ⟨p⟩ := p
  cases p with
  | nil => exact False.elim (e rfl)
  | cons h _ => exact ⟨_,h.2.1,h.2.2⟩

private theorem restrained_of_outer_nontrivial {S : Finset V} (h : Outer G S)
    (other : ∀ u∉S, ∃ v∉S, u≠v) : Restrained G S :=
  ⟨h.1,fun u hu => by
    obtain ⟨v,hv,he⟩ := other u hu
    exact next_of_outside (h.2 u hu v hv) he⟩

noncomputable def restrainedNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ Restrained G S}

noncomputable def outerNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ Outer G S}

private theorem restrained_univ [Fintype V] : Restrained G univ := by
  exact ⟨fun u hu => (hu (mem_univ u)).elim,fun u hu => (hu (mem_univ u)).elim⟩

private theorem outer_univ [Fintype V] : Outer G univ := by
  exact ⟨fun u hu => (hu (mem_univ u)).elim,fun u hu => (hu (mem_univ u)).elim⟩

private theorem min_restrained [Fintype V] : ∃ S : Finset V,
    S.card=restrainedNum G ∧ Restrained G S :=
  Nat.sInf_mem (s := {n | ∃ S : Finset V, S.card=n ∧ Restrained G S})
    ⟨_,univ,rfl,restrained_univ⟩

private theorem min_outer [Fintype V] : ∃ S : Finset V,
    S.card=outerNum G ∧ Outer G S :=
  Nat.sInf_mem (s := {n | ∃ S : Finset V, S.card=n ∧ Outer G S})
    ⟨_,univ,rfl,outer_univ⟩

private theorem r_le {S : Finset V} (h : Restrained G S) : restrainedNum G ≤ S.card :=
  Nat.sInf_le (s := {n | ∃ S : Finset V, S.card=n ∧ Restrained G S}) ⟨S,rfl,h⟩

private theorem o_le {S : Finset V} (h : Outer G S) : outerNum G ≤ S.card :=
  Nat.sInf_le (s := {n | ∃ S : Finset V, S.card=n ∧ Outer G S}) ⟨S,rfl,h⟩

theorem restrained_le_outer_add_one [Fintype V] : restrainedNum G ≤ outerNum G+1 := by
  classical
  obtain ⟨S,hS,hO⟩ := min_outer (G:=G)
  by_cases other : ∀ u∉S, ∃ v∉S, u≠v
  · have h := r_le (restrained_of_outer_nontrivial hO other)
    omega
  · push Not at other
    obtain ⟨u,hu,only⟩ := other
    have H : insert u S = univ := by
      ext w
      simp only [mem_insert,mem_univ,iff_true]
      by_cases W : w ∈ S
      · exact Or.inr W
      · exact Or.inl (only w W).symm
    have N : restrainedNum G ≤ (insert u S).card := H.symm ▸ r_le restrained_univ
    rw [card_insert_of_notMem hu] at N
    exact hS ▸ N

def HasInternalEdge (G : SimpleGraph V) : Prop :=
  ∃ x y, G.Adj x y ∧
    (∃ z, z≠y ∧ G.Adj x z) ∧ (∃ w, w≠x ∧ G.Adj y w)

private theorem of_internalEdge [Fintype V] (h : HasInternalEdge G) :
    outerNum G+2 ≤ Fintype.card V := by
  classical
  obtain ⟨x,y,hxy,⟨z,hzy,hxz⟩,w,hwx,hyw⟩ := h
  let D := (univ : Finset V) \ {x,y}
  have dout (v : V) : v∉D ↔ v=x ∨ v=y := by
    simp [D]
    tauto
  have zD : z∈D := by
    have no : ¬z∉D := fun q => (dout z).mp q |>.elim hxz.ne.symm hzy
    exact not_not.mp no
  have wD : w∈D := by
    have no : ¬w∉D := fun q => (dout w).mp q |>.elim hwx hyw.ne.symm
    exact not_not.mp no
  have H : Outer G D := by
    constructor
    · intro a ha
      rcases (dout a).mp ha with rfl|rfl
      · exact ⟨z,zD,hxz⟩
      · exact ⟨w,wD,hyw⟩
    · intro a ha b hb
      rcases (dout a).mp ha with rfl|rfl <;> rcases (dout b).mp hb with rfl|rfl
      · exact .rfl
      · exact Adj.reachable (G:=Outside G D) ⟨ha,hb,hxy⟩
      · exact Adj.reachable (G:=Outside G D) ⟨ha,hb,hxy.symm⟩
      · exact .rfl
  have hD : D.card+2=Fintype.card V := by
    have e := card_sdiff_add_card_eq_card (s := ({x,y} : Finset V))
      (t := (univ : Finset V)) (subset_univ _)
    change D.card + ({x,y}:Finset V).card = _ at e
    simpa [card_pair hxy.ne] using e
  have b := o_le H
  omega

private theorem compare_of_internal [Fintype V] (h : HasInternalEdge G) :
    restrainedNum G ≤ outerNum G := by
  classical
  obtain ⟨S,hS,hO⟩ := min_outer (G:=G)
  have size := of_internalEdge h
  have other : ∀ u∉S, ∃ v∉S, u≠v := by
    intro u hu
    by_contra hb
    push Not at hb
    have H : insert u S = univ := by
      ext w
      simp only [mem_insert,mem_univ,iff_true]
      by_cases W : w∈S
      · exact Or.inr W
      · exact Or.inl (hb w W).symm
    have F := congrArg Finset.card H
    rw [card_insert_of_notMem hu,card_univ] at F
    omega
  exact hS ▸ r_le (restrained_of_outer_nontrivial hO other)

private theorem full_of_no_internal {S : Finset V} [Fintype V] (h : ¬HasInternalEdge G)
    (hS : Restrained G S) : S=univ := by
  classical
  ext u
  simp only [mem_univ,iff_true]
  by_contra hu
  obtain ⟨v,hv,he⟩ := hS.2 u hu
  obtain ⟨w,hw,ex⟩ := hS.1 u hu
  obtain ⟨z,hz,ey⟩ := hS.1 v hv
  exact h ⟨u,v,he,⟨w,fun e=>hv (e ▸ hw),ex⟩,⟨z,fun e=>hu (e ▸ hz),ey⟩⟩

theorem strict_iff [Fintype V] :
    outerNum G < restrainedNum G ↔ (∃ x y, G.Adj x y) ∧ ¬HasInternalEdge G := by
  classical
  constructor
  · intro h
    have a : ∃ x y, G.Adj x y := by
      by_contra none
      obtain ⟨S,hS,hO⟩ := min_outer (G:=G)
      have F : S=univ := by
        ext u
        simp only [mem_univ,iff_true]
        by_contra hu
        obtain ⟨v,_,e⟩ := hO.1 u hu
        exact none ⟨u,v,e⟩
      have b : restrainedNum G ≤ S.card := F.symm ▸ r_le restrained_univ
      omega
    exact ⟨a,fun e=>(Nat.not_le_of_lt h) (compare_of_internal e)⟩
  · rintro ⟨⟨x,y,hxy⟩,h⟩
    obtain ⟨T,hT,hR⟩ := min_restrained (G:=G)
    have F : T=univ := full_of_no_internal h hR
    let D : Finset V := univ.erase x
    have K (a : V) : a∉D ↔ a=x := by simp [D]
    have hD : Outer G D := by
      constructor
      · intro a ha
        rcases (K a).mp ha with rfl
        exact ⟨y,mem_erase.mpr ⟨hxy.ne.symm,mem_univ _⟩,hxy⟩
      · intro a ha b hb
        rcases (K a).mp ha with rfl
        rcases (K b).mp hb with rfl
        exact .rfl
    have c := o_le hD
    rw [F,card_univ] at hT
    have d : D.card = Fintype.card V - 1 := by
      change ((univ : Finset V).erase x).card = _
      rw [card_erase_of_mem (mem_univ _),card_univ]
    have n : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    omega

theorem normalized_518_literal [Fintype V] [DecidableRel G.Adj]
    (hc : ∀ n : ℕ, IsEmpty (cycleGraph (n+4) ↪g G))
    (he : ∀ v, Even (G.degree v)) {S : Finset V}
    (hI : Independent G S) (hD : Dominates G S) : Restrained G S :=
  normalized_518 (chordal_of_no_induced hc) he hI hD

theorem normalized_504 [Fintype V] : restrainedNum G-1≤outerNum G := by
  have h := restrained_le_outer_add_one (G:=G)
  omega

#print axioms normalized_518_literal
#print axioms normalized_504
#print axioms triangle_of_nonbridge
#print axioms no_bridge_of_even
#print axioms normalized_518
#print axioms restrained_le_outer_add_one
#print axioms strict_iff
end ChordalRestrained
