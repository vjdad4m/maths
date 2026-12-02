import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Source section: OreSpliceIndex189.lean -/


namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem getVert_injective_on {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) {i j : ℕ} (hi : i≤p.length) (hj : j≤p.length)
    (h : p.getVert i=p.getVert j) : i=j := by
  have hi' : i < p.support.length := by rw [length_support]; omega
  have hj' : j < p.support.length := by rw [length_support]; omega
  have eqi : p.getVert i = p.support[i] := Option.some.inj
    ((getVert_eq_support_getElem? p hi).trans (List.getElem?_eq_getElem hi'))
  have eqj : p.getVert j = p.support[j] := Option.some.inj
    ((getVert_eq_support_getElem? p hj).trans (List.getElem?_eq_getElem hj'))
  exact hp.support_nodup.getElem_inj_iff.mp (eqi.symm.trans (h.trans eqj))

omit [DecidableEq V] in
/-- Two endpoint neighborhoods hitting a spanning path in more slots than there
are consecutive pairs force an Ore splice. The counted graph and the ambient
path graph need not coincide. -/
theorem ore_splice_index {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (all : ∀ v, v ∈ p.support) (big : p.length < H.degree a + H.degree b) :
    ∃ i < p.length, H.Adj a (p.getVert (i+1)) ∧ H.Adj b (p.getVert i) := by
  let A := (range p.length).filter (fun i=>H.Adj a (p.getVert (i+1)))
  let B := (range p.length).filter (fun i=>H.Adj b (p.getVert i))
  have ca : A.card = H.degree a := by
    rw [← card_neighborFinset_eq_degree]
    apply card_bij (fun i _=>p.getVert (i+1))
    · intro i hi
      exact (mem_neighborFinset H a _).mpr (mem_filter.mp hi).2
    · intro i hi j hj eq
      have il := mem_range.mp (mem_filter.mp hi).1
      have jl := mem_range.mp (mem_filter.mp hj).1
      have q := getVert_injective_on p hp (by omega) (by omega) eq
      omega
    · intro z hz
      have adj := (mem_neighborFinset H a _).mp hz
      obtain ⟨k,rfl,hk⟩ := mem_support_iff_exists_getVert.mp (all z)
      have kn : k≠0 := by
        rintro rfl
        simp at adj
      refine ⟨k-1,?_,?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega),?_⟩
        convert adj using 2
        omega
      · congr 1
        omega
  have cb : B.card = H.degree b := by
    rw [← card_neighborFinset_eq_degree]
    apply card_bij (fun i _=>p.getVert i)
    · intro i hi
      exact (mem_neighborFinset H b _).mpr (mem_filter.mp hi).2
    · intro i hi j hj eq
      have il := mem_range.mp (mem_filter.mp hi).1
      have jl := mem_range.mp (mem_filter.mp hj).1
      exact getVert_injective_on p hp (by omega) (by omega) eq
    · intro z hz
      have adj := (mem_neighborFinset H b _).mp hz
      obtain ⟨k,rfl,hk⟩ := mem_support_iff_exists_getVert.mp (all z)
      have kn : k≠p.length := by
        rintro rfl
        simp at adj
      exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),adj⟩,rfl⟩
  have nd : ¬Disjoint A B := by
    intro dis
    have sub : A∪B ⊆ range p.length := by
      intro i h
      exact (mem_union.mp h).elim (fun ha=>(mem_filter.mp ha).1) (fun hb=>(mem_filter.mp hb).1)
    have cap := card_le_card sub
    rw [card_union_of_disjoint dis,ca,cb,card_range] at cap
    omega
  obtain ⟨i,ha,hb⟩ := not_disjoint_iff.mp nd
  exact ⟨i,mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

#print axioms ore_splice_index
end Graffiti189Ore

namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

private theorem split_path_edge {a b : V} (p : G.Walk a b) (j : ℕ) (hj : j < p.length) :
    (p.take j).append (.cons (p.adj_getVert_succ hj) (p.drop (j+1))) = p := by
  induction p generalizing j with
  | nil => simp at hj
  | @cons a u b e p ih =>
    cases j with
    | zero =>
      cases p <;> rfl
    | succ j =>
      have hj' : j < p.length := by simpa using hj
      exact congrArg (Walk.cons e) (ih j hj')

/-- The endpoint splice uses a prefix followed by the reversed suffix,
without losing or repeating vertices. -/
theorem ore_spliced_path {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (i : ℕ) (hi : i < p.length)
    (jump : G.Adj b (p.getVert i)) :
    ∃ q : G.Walk a (p.getVert (i+1)), q.IsPath ∧
      ∀ v, v ∈ q.support ↔ v ∈ p.support := by
  let l := p.take i
  let r := p.drop (i+1)
  let q := l.append (.cons jump.symm r.reverse)
  have split := split_path_edge p i hi
  have ps : p.support = l.support ++ r.support := by
    conv_lhs => rw [←split]
    simp only [support_append, support_cons, List.tail_cons, l, r]
  have qs : q.support = l.support ++ r.support.reverse := by
    simp only [q, support_append, support_cons, List.tail_cons, support_reverse]
  refine ⟨q, ?_, ?_⟩
  · rw [isPath_def, qs, List.nodup_append]
    have h := hp.support_nodup
    rw [ps, List.nodup_append] at h
    exact ⟨h.1, List.nodup_reverse.mpr h.2.1,
      fun x hx y hy eq => h.2.2 x hx y (List.mem_reverse.mp hy) eq⟩
  · intro v
    simp [qs, ps]

#print axioms ore_spliced_path
end Graffiti189Ore

namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

/-- A closed spanning walk whose tail visits every vertex exactly once. -/
def SpanningRing {a : V} (p : G.Walk a a) : Prop :=
  p.support.tail.Nodup ∧ ∀ v, v ∈ p.support.tail

theorem ore_ring [Fintype V] [DecidableRel G.Adj] {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (all : ∀ v, v ∈ p.support)
    (big : p.length < G.degree a + G.degree b) :
    ∃ c : G.Walk a a, SpanningRing c := by
  obtain ⟨i,hi,ha,hb⟩ := ore_splice_index (H:=G) p hp all big
  obtain ⟨q,hq,hs⟩ := ore_spliced_path p hp i hi hb
  refine ⟨.cons ha q.reverse,?_⟩
  constructor
  · simpa only [support_cons,List.tail_cons,support_reverse,List.nodup_reverse] using hq.support_nodup
  · intro v
    simpa only [support_cons,List.tail_cons,support_reverse,List.mem_reverse] using (hs v).mpr (all v)

#print axioms ore_ring
end Graffiti189Ore

namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

private theorem edge_at_index {a b : V} (p : G.Walk a b) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ j < p.length, s(p.getVert j,p.getVert (j+1)) = e := by
  induction p with
  | nil => simp at he
  | @cons u v w uv p ih =>
    rcases List.mem_cons.mp he with h|h
    · exact ⟨0, by simp, by simpa using h.symm⟩
    · obtain ⟨j,hj,hs⟩ := ih h
      exact ⟨j+1, by simpa using hj, by simpa using hs⟩

/-- Cutting a cyclic spanning order at any edge produces a spanning path;
every remaining edge is drawn from the prefix or suffix at that cut. -/
theorem cut_spanning_ring {a : V} {c : G.Walk a a} (hc : SpanningRing c)
    {e : Sym2 V} (he : e ∈ c.edges) (nod : c.edges.Nodup) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧
      (∀ v, v ∈ p.support) ∧ s(x,y)=e ∧
      (∀ f ∈ p.edges, f ∈ c.edges ∧ f≠e) := by
  classical
  obtain ⟨j,hj,hj'⟩ := edge_at_index c he
  let l := c.take j
  let r := c.drop (j+1)
  let p := r.append l
  have split := split_path_edge c j hj
  have cs : c.support = l.support ++ r.support := by
    conv_lhs => rw [←split]
    simp only [support_append, support_cons, List.tail_cons, l,r]
  have tail : c.support.tail = l.support.tail ++ r.support := by
    rw [cs, ← cons_tail_support l]; rfl
  have ps : p.support = r.support ++ l.support.tail := by
    simp only [p,support_append]
  have perm : p.support.Perm c.support.tail := by
    rw [ps,tail]
    exact List.perm_append_comm
  have ces : c.edges = l.edges ++ (e :: r.edges) := by
    conv_lhs => rw [←split]
    simp only [edges_append, edges_cons, l,r,hj']
  have pes : p.edges = r.edges ++ l.edges := by
    simp only [p,edges_append]
  refine ⟨_,_,p, IsPath.mk' (perm.nodup_iff.mpr hc.1), fun v => perm.mem_iff.mpr (hc.2 v), ?_, ?_⟩
  · rw [Sym2.eq_swap]
    exact hj'
  · intro f hf
    have nod' := nod
    rw [ces,List.nodup_append,List.nodup_cons] at nod'
    rw [pes] at hf
    rcases List.mem_append.mp hf with fr|fl
    · exact ⟨ces ▸ List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr fr))),
        fun eq=>nod'.2.1.1 (eq ▸ fr)⟩
    · exact ⟨ces ▸ List.mem_append.mpr (Or.inl fl),
        fun eq=>nod'.2.2 f fl f (List.mem_cons.mpr (Or.inl eq)) rfl⟩

#print axioms cut_spanning_ring
end Graffiti189Ore


/- Source section: OreClosure189.lean -/


namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*}

def cap (G : SimpleGraph V) (P : V → Prop) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none, none => False
    | some x, none => P x
    | none, some y => P y
    | some x, some y => G.Adj x y
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> try exact id
    exact fun h => G.adj_symm h
  loopless := by constructor; intro x; cases x <;> simp

instance (G : SimpleGraph V) (P : V → Prop) [DecidableRel G.Adj]
    [DecidablePred P] : DecidableRel (cap G P).Adj := by
  intro x y
  cases x <;> cases y <;> unfold cap <;> infer_instance

def liftCap (G : SimpleGraph V) (P : V → Prop) : G →g cap G P where
  toFun := some
  map_rel' := id

theorem liftCap_injective (G : SimpleGraph V) (P : V → Prop) :
    Function.Injective (liftCap G P) := fun _ _ h=>Option.some.inj h

private theorem liftCap_support {G : SimpleGraph V} {P : V → Prop}
    {a b : V} (p : G.Walk a b) :
    (p.map (liftCap G P)).support = p.support.map some := by
  exact support_map _ _

theorem degree_cap_universal (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V) :
    (cap G (fun _=>True)).degree (some x) = G.degree x + 1 := by
  classical
  let H := cap G (fun _=>True)
  let I : V ↪ Option V := ⟨some, Option.some_injective V⟩
  have e : H.neighborFinset (some x) = insert none ((G.neighborFinset x).map I) := by
    ext v
    cases v with
    | none => rw [H.mem_neighborFinset]; simp [H,cap]
    | some q => rw [H.mem_neighborFinset]; simp [H,cap,I]
  change (H.neighborFinset (some x)).card = _
  have Hnot : (none : Option V) ∉ (G.neighborFinset x).map I := by simp [I]
  rw [e,card_insert_of_notMem Hnot, card_map,card_neighborFinset_eq_degree]

private theorem unliftCap {G : SimpleGraph V} {P : V → Prop}
    {a : V} {b : Option V} (p : (cap G P).Walk (.some a) b)
    (none_off : none ∉ p.support) :
    ∃ y : V, b=some y ∧ ∃ q : G.Walk a y, p.support=q.support.map some := by
  generalize ha : some a = va at p
  induction p generalizing a with
  | nil => exact ⟨a,ha.symm,.nil,by simp [←ha]⟩
  | @cons x v z e p ih =>
    subst x
    cases v with
    | none => exact False.elim (none_off (by simp))
    | some w =>
      obtain ⟨y,hy,q,hq⟩ := ih (a:=w) rfl (fun h=>none_off (by simp [h]))
      refine ⟨y,hy,.cons e q,?_⟩
      change some a :: p.support = some a :: q.support.map some
      rw [hq]

#print axioms degree_cap_universal
end Graffiti189Ore

namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} {G : SimpleGraph V}

theorem cap_ring {P : V→Prop} {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (all : ∀ x, x ∈ p.support) (ab : a≠b) (ha : P a) (hb : P b) :
    ∃ c : (cap G P).Walk none none, SpanningRing c ∧ c.edges.Nodup ∧
      c.edges = s(none,some a) :: p.edges.map (Sym2.map some) ++ [s(some b,none)] := by
  let p' : (cap G P).Walk (some a) (some b) := p.map (liftCap G P)
  have na : (cap G P).Adj none (some a) := ha
  have bn : (cap G P).Adj (some b) none := hb
  let c := Walk.cons na (p'.concat bn)
  have ctail : c.support.tail = (p.support.map some).concat none := by
    change (p'.concat bn).support = _
    rw [support_concat]
    rw [List.concat_eq_append]
    change (p.map (liftCap G P)).support ++ [none] = _
    rw [liftCap_support]
  have ce : c.edges = s(none,some a) :: p.edges.map (Sym2.map some) ++ [s(some b,none)] := by
    change s(none,some a) :: (p'.concat bn).edges = _
    rw [edges_concat, List.concat_eq_append]
    exact congrArg (fun l => s(none,some a) :: l ++ [s(some b,none)]) (edges_map (liftCap G P) p)
  have off : (none : Option V) ∉ p.support.map some := by simp
  have c' : p'.edges = p.edges.map (Sym2.map some) := edges_map _ _
  have npath : p'.IsPath := IsPath.mk' (liftCap_support p ▸ List.Nodup.map (fun _ _ h=>Option.some.inj h) hp.support_nodup)
  have absent (x : V) : s(none,some x) ∉ p'.edges := fun h => by
    have k := p'.fst_mem_support_of_mem_edges h
    exact off (liftCap_support p ▸ k)
  have ab' : s(none,(some a : Option V)) ≠ s(some b,none) := by
    intro h
    rw [Sym2.eq_swap] at h
    have h' := (Sym2.eq_iff.mp h)
    simp [ab] at h'
  refine ⟨c,⟨?_,?_⟩,?_,ce⟩
  · rw [ctail,List.concat_eq_append,List.nodup_append]
    exact ⟨List.Nodup.map (fun _ _ h=>Option.some.inj h) hp.support_nodup,
      by simp, fun w hw z hz hne => off ((hne.trans (List.mem_singleton.mp hz)) ▸ hw)⟩
  · intro x
    rw [ctail,List.concat_eq_append,List.mem_append]
    cases x with
    | none => exact Or.inr (by simp)
    | some z => exact Or.inl (List.mem_map.mpr ⟨z,all z,rfl⟩)
  · rw [ce,←c', List.cons_append, List.nodup_cons,List.nodup_append]
    refine ⟨?_,npath.edges_nodup,by simp,?_⟩
    · simp [absent a,ab']
    · intro e he f hf h
      have eq : e = s(some b,none) := h.trans (List.mem_singleton.mp hf)
      rw [eq, Sym2.eq_swap] at he
      exact absent b he

#print axioms cap_ring
end Graffiti189Ore

namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

theorem ring_to_cap_path {P : V→Prop} [DecidableEq V] {a : Option V}
    (c : (cap G P).Walk a a) (hc : SpanningRing c) :
    ∃ x y : V, ∃ p : G.Walk x y, P x ∧ P y ∧ p.IsPath ∧ ∀ v, v ∈ p.support := by
  have hn : none ∈ c.support := List.mem_of_mem_tail (hc.2 none)
  let r := c.rotate none hn
  have rr : SpanningRing r := by
    have e := (support_rotate c none hn).perm
    exact ⟨e.nodup_iff.mpr hc.1, fun v=>e.mem_iff.mpr (hc.2 v)⟩
  clear_value r
  cases r with
  | nil =>
    have h := rr.2 none
    simp at h
  | cons v p =>
    rename_i e
    cases e with
    | none => exact False.elim (by exact v)
    | some x =>
      have pp : p.IsPath := IsPath.mk' rr.1
      have all0 := rr.2
      change ∀ w, w ∈ p.support at all0
      have all : ∀ w, w ∈ p.reverse.support := by simpa only [support_reverse,List.mem_reverse] using all0
      generalize ep : p.reverse = q at all
      have qp : q.IsPath := ep ▸ pp.reverse
      cases q with
      | cons ez rest =>
        rename_i z
        cases z with
        | none => exact False.elim (by exact ez)
        | some y =>
          obtain ⟨u,hu,l,hl⟩ := unliftCap rest ((cons_isPath_iff ez rest).1 qp).2
          have xu : x=u := Option.some.inj hu
          subst u
          have lup : l.IsPath := by
            have ln := ((cons_isPath_iff ez rest).1 qp).1.support_nodup
            exact IsPath.mk' (List.Nodup.of_map some (hl ▸ ln))
          refine ⟨x,y,l.reverse,v,ez,lup.reverse,?_⟩
          intro w
          rw [support_reverse,List.mem_reverse]
          have mem := all (some w)
          simp only [support_cons,List.mem_cons,reduceCtorEq, false_or,hl,List.mem_map] at mem
          obtain ⟨z,hz,eq⟩ := mem
          exact Option.some.inj eq ▸ hz

#print axioms ring_to_cap_path
end Graffiti189Ore

namespace Graffiti189Ore
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

def Traceable (G : SimpleGraph V) : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b, p.IsPath ∧ ∀ v, v ∈ p.support

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem only_cap {u v : V}
    (only : ∀ x y, H.Adj x y → G.Adj x y ∨ s(x,y)=s(u,v)) :
    ∀ x y : Option V, (cap H (fun _=>True)).Adj x y →
      (cap G (fun _=>True)).Adj x y ∨ s(x,y)=s(some u,some v) := by
  intro x y e
  cases x <;> cases y <;> try exact Or.inl e
  obtain g|g := only _ _ e
  · exact Or.inl g
  · exact Or.inr (congrArg (Sym2.map some) g)

omit [Fintype V] [DecidableEq V] in
private theorem only_edgeSet {W : Type*} {A B : SimpleGraph W} {k : Sym2 W}
    (only : ∀ x y, B.Adj x y → A.Adj x y ∨ s(x,y)=k) :
    ∀ e ∈ B.edgeSet, e ∈ A.edgeSet ∨ e=k := by
  intro e
  induction e using Sym2.ind with
  | h x y => simpa only [SimpleGraph.mem_edgeSet] using only x y

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem traceable_closure_one {u v : V}
    (only : ∀ x y, H.Adj x y → G.Adj x y ∨ s(x,y)=s(u,v))
    (deg : Fintype.card V ≤ G.degree u + G.degree v + 1)
    (ht : Traceable H) : Traceable G := by
  classical
  obtain ⟨a,b,p,hp,all⟩ := ht
  by_cases h : s(u,v) ∈ p.edges
  swap
  · have ed : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      exact (only_edgeSet only e (p.edges_subset_edgeSet he)).resolve_right
        (fun eq=>h (eq ▸ he))
    let q := p.transfer G ed
    have qs : q.support=p.support := support_transfer p ed
    exact ⟨a,b,q,IsPath.mk' (qs ▸ hp.support_nodup),fun w=>qs ▸ all w⟩
  have ab : a≠b := by
    intro eq
    subst b
    have e0 : 0=p.length := (hp.getVert_eq_end_iff (Nat.zero_le _)).mp (by simp)
    cases p with
    | nil => simp at h
    | cons hxy rest => simp at e0
  obtain ⟨c,hc,cn,_⟩ := cap_ring (P:=fun _=>True) p hp all ab trivial trivial
  have he : s((some u : Option V),some v) ∈ c.edges := by
    rename_i hen
    rw [hen]
    simp only [List.cons_append,List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩))
  obtain ⟨x,y,w,wp,wa,xye,we⟩ := cut_spanning_ring hc he cn
  have transfer : ∀ e ∈ w.edges, e ∈ (cap G (fun _=>True)).edgeSet := by
    intro e he'
    obtain ⟨_,hn⟩ := we e he'
    exact (only_edgeSet (only_cap only) e (w.edges_subset_edgeSet he')).resolve_right hn
  let q := w.transfer (cap G (fun _=>True)) transfer
  have qs : q.support=w.support := support_transfer w transfer
  have qp : q.IsPath := IsPath.mk' (qs ▸ wp.support_nodup)
  have qa : ∀ z, z ∈ q.support := fun z=>qs ▸ wa z
  have eqlen : q.length + 1 = Fintype.card (Option V) := by
    rw [← length_support,← List.toFinset_card_of_nodup qp.support_nodup]
    have e : q.support.toFinset=univ := eq_univ_of_forall (fun z=>List.mem_toFinset.mpr (qa z))
    rw [e,card_univ]
  have ends := Sym2.eq_iff.mp xye
  have dsum : q.length < (cap G (fun _=>True)).degree x + (cap G (fun _=>True)).degree y := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [degree_cap_universal,degree_cap_universal] <;>
      simp only [Fintype.card_option] at eqlen <;> omega
  obtain ⟨ring,hr⟩ := ore_ring q qp qa dsum
  obtain ⟨x',y',p',_,_,path,all'⟩ := ring_to_cap_path ring hr
  exact ⟨x',y',p',path,all'⟩

#print axioms traceable_closure_one
end Graffiti189Ore

/- Source section: TraceDensity.lean -/


open Finset
open scoped BigOperators
namespace SparseOreComplement

/-- If each of Δ neighbours has degree at least n−Δ, having very few edges
forces the maximum degree to be n−2 or n−3. -/
theorem degree_window (n m D q : ℕ) (hn : 9 ≤ n) (hq : 2 ≤ q)
    (split : D+q=n) (half : n ≤ 2*D)
    (bound : D*(q+1) ≤ 2*m) (sparse : m+6 ≤ 2*n) :
    q=2 ∨ (q=3 ∧ m+6=2*n) := by
  by_cases e : q=2
  · exact Or.inl e
  have q3 : 3 ≤ q := by omega
  have d5 : 5 ≤ D := by omega
  have a : (0 : ℤ) ≤ (q : ℤ)-3 := by omega
  have b : (1 : ℤ) ≤ (D : ℤ)-4 := by omega
  have h : (0 : ℤ) ≤ ((q : ℤ)-3) * ((D : ℤ)-4) := mul_nonneg a (by omega)
  have ex : (q : ℤ)-3 ≤ ((q : ℤ)-3) * ((D : ℤ)-4) := by
    simpa using mul_le_mul_of_nonneg_left b a
  have eq : ((q : ℤ)-3) * ((D : ℤ)-4) = (D : ℤ)*((q : ℤ)+1)-4*((n : ℤ)-3) := by
    have s : (D : ℤ)+(q : ℤ)=n := by exact_mod_cast split
    nlinarith
  have bd : (D : ℤ)*((q : ℤ)+1) ≤ 2*(m : ℤ) := by exact_mod_cast bound
  have c : (m : ℤ)+6 ≤ 2*(n : ℤ) := by exact_mod_cast sparse
  exact Or.inr ⟨by linarith, by omega⟩

/-- An abstract degree accounting argument for a sparse graph whose every edge
joins vertices with total degree at least n. The two graph-specific inputs are
the edge bound away from one vertex and the star test. -/
theorem sparse_impossible {V : Type*} [DecidableEq V] [Fintype V]
    (adj : V → V → Prop) [DecidableRel adj]
    (irrefl : ∀ x, ¬ adj x x)
    (d : V → ℕ) (v : V) (m : ℕ)
    (n : ℕ) (hn : 9 ≤ n)
    (deg : ∀ x, (univ.filter (adj x)).card = d x)
    (top : ∀ x, d x ≤ d v) (notUniversal : d v + 2 ≤ n)
    (handshake : (∑ x, d x) = 2*m)
    (rich : ∀ {x y}, adj x y → n ≤ d x+d y)
    (outer : ∀ {x y}, adj x y → x ≠ v → y ≠ v → d x+d y+d v ≤ m+3)
    (edge : ∃ x y, adj x y) (sparse : m+6 ≤ 2*n) : False := by
  classical
  let D := d v
  let q := n-D
  let N := univ.filter (adj v)
  have hcard : N.card = D := deg v
  have hno : v ∉ N := fun h => irrefl v (mem_filter.mp h).2
  have hsplit : D+q=n := by dsimp [D,q]; omega
  have hq : 2 ≤ q := by dsimp [D,q]; omega
  have hnbr : ∀ w ∈ N, q ≤ d w := by
    intro w hw
    have rr := rich (mem_filter.mp hw).2
    dsimp [D,q] at *
    omega
  have hhalf : n ≤ 2*D := by
    obtain ⟨x,y,hxy⟩ := edge
    have h := rich hxy
    have hx := top x
    have hy := top y
    dsimp [D]
    omega
  have hsum : ∑ x ∈ insert v N, d x ≤ 2*m :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq handshake
  have lb : D*q ≤ ∑ x ∈ N, d x := by
    simpa [sum_const, hcard, Nat.mul_comm] using sum_le_sum hnbr
  have hbound : D*(q+1) ≤ 2*m := by
    rw [sum_insert hno] at hsum
    rw [Nat.mul_succ]
    dsimp [D] at *
    omega
  have exists_outer : ∃ x y, adj x y ∧ x ≠ v ∧ y ≠ v := by
    by_contra! h
    have dpos : 0 < d v := by dsimp [D] at *; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < N.card by rw [hcard]; exact dpos)
    have wv : w ≠ v := fun e => hno (e ▸ hw)
    have cnt : d w ≤ 1 := by
      rw [← deg w, ← Finset.card_singleton v]
      apply Finset.card_le_card
      intro x hx
      exact mem_singleton.mpr (h w x (mem_filter.mp hx).2 wv)
    have lw := hnbr w hw
    omega
  obtain ⟨x,y,hxy,hx,hy⟩ := exists_outer
  obtain two | ⟨three, tight⟩ := degree_window n m D q hn hq hsplit hhalf hbound sparse
  · have hh := outer hxy hx hy
    have rr := rich hxy
    dsimp [D] at *
    omega
  · have each : ∀ w, w ≠ v → d w ≤ 3 := by
      intro w hw
      by_cases hwN : w ∈ N
      · have hb : (N.erase w).card = D-1 := by rw [card_erase_of_mem hwN, hcard]
        have hl : (D-1)*3 ≤ ∑ z ∈ N.erase w, d z := by
          have lower : ∀ z ∈ N.erase w, 3 ≤ d z := fun z hz => three ▸ hnbr z (mem_erase.mp hz).2
          simpa [sum_const, hb, Nat.mul_comm] using sum_le_sum lower
        have hree : (∑ z ∈ N.erase w, d z)+d w = ∑ z ∈ N, d z :=
          sum_erase_add _ _ hwN
        rw [sum_insert hno] at hsum
        dsimp [D] at *
        omega
      · have hnot : w ∉ insert v N := by simp [hw,hwN]
        have hh : ∑ z ∈ insert w (insert v N), d z ≤ 2*m :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq handshake
        rw [sum_insert hnot, sum_insert hno] at hh
        rw [three] at lb
        dsimp [D] at *
        omega
    have xe := each x hx
    have ye := each y hy
    have rr := rich hxy
    omega

end SparseOreComplement
#print axioms SparseOreComplement.sparse_impossible

-- During local checks this text is appended to Accounting.lean.
open Finset
open scoped BigOperators
namespace SparseOreComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem incidence_pair (x y : V) (hne : x ≠ y) :
    G.incidenceFinset x ∩ G.incidenceFinset y ⊆ {s(x,y)} := by
  intro e he
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp he
  have mx := (G.mem_incidenceFinset x e).1 hx
  have my := (G.mem_incidenceFinset y e).1 hy
  exact mem_singleton.mpr ((Sym2.mem_and_mem_iff hne).mp ⟨mx.2,my.2⟩)

theorem degree_three_le_edges_add_three (x y v : V)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v) :
    G.degree x + G.degree y + G.degree v ≤ G.edgeFinset.card+3 := by
  let X := G.incidenceFinset x
  let Y := G.incidenceFinset y
  let A := G.incidenceFinset v
  have p : (X∩Y).card ≤ 1 := by
    simpa [X,Y] using card_le_card (incidence_pair G x y hxy)
  have q : ((X∪Y)∩A).card ≤ 2 := by
    have sub : (X∪Y)∩A ⊆ {s(x,v), s(y,v)} := by
      intro e he
      obtain ⟨hu,ha⟩ := mem_inter.mp he
      rcases mem_union.mp hu with hx | hy
      · exact mem_insert_self _ _ |> fun hh =>
          (mem_singleton.mp (incidence_pair G x v hxv (mem_inter.mpr ⟨hx,ha⟩))) ▸ hh
      · exact mem_insert_of_mem (mem_singleton.mpr
          (mem_singleton.mp (incidence_pair G y v hyv (mem_inter.mpr ⟨hy,ha⟩))))
    have bound := card_insert_le s(x,v) ({s(y,v)} : Finset (Sym2 V))
    rw [card_singleton] at bound
    exact (card_le_card sub).trans bound
  have allsub : X∪Y∪A ⊆ G.edgeFinset :=
    union_subset (union_subset (G.incidenceFinset_subset x) (G.incidenceFinset_subset y))
      (G.incidenceFinset_subset v)
  have b := card_le_card allsub
  have e1 := card_union_add_card_inter X Y
  have e2 := card_union_add_card_inter (X∪Y) A
  simp only [X,Y,A, G.card_incidenceFinset_eq_degree] at e1 e2
  dsimp [X,Y,A] at p q b
  omega

/-- A nonempty edge set with the complement Ore condition and no universal
vertex has at least 2n−5 edges, for n≥9. -/
theorem complement_bound (hn : 9 ≤ Fintype.card V)
    (hmax : ∀ v, G.degree v+2 ≤ Fintype.card V)
    (hr : ∀ ⦃x y⦄, G.Adj x y → Fintype.card V ≤ G.degree x+G.degree y)
    (he : ∃ x y, G.Adj x y) :
    2*Fintype.card V ≤ G.edgeFinset.card+5 := by
  by_contra! h
  obtain ⟨a,b,hab⟩ := he
  let : Nonempty V := ⟨a⟩
  obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
  have top : ∀ x, G.degree x ≤ G.degree v := fun x => hv ▸ G.degree_le_maxDegree x
  have deg : ∀ x, (univ.filter (G.Adj x)).card = G.degree x := by
    intro x
    congr 1
    ext y
    simp
  exact sparse_impossible G.Adj (fun x => G.loopless.irrefl x) (fun w => G.degree w) v G.edgeFinset.card
    (Fintype.card V) hn deg top (hmax v) G.sum_degrees_eq_twice_card_edges (fun h => hr h)
    (fun hxy hx hy => degree_three_le_edges_add_three G _ _ _ hxy.ne hx hy) ⟨a,b,hab⟩ (by omega)

end SparseOreComplement
#print axioms SparseOreComplement.complement_bound
namespace SparseOreComplement

open Graffiti189Ore

private theorem top_traceable {V : Type*} [Fintype V] (hn : 0 < Fintype.card V) :
    Traceable (⊤ : SimpleGraph V) := by
  let e := (Fintype.equivFin V).symm
  let p := List.ofFn e
  have hp : p.Nodup := List.nodup_ofFn.mpr e.injective
  have hlen : p.length = Fintype.card V := List.length_ofFn
  have hne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hc : p.IsChain (⊤ : SimpleGraph V).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [SimpleGraph.top_adj]
    intro eq
    have he := hp.getElem_inj_iff.mp eq
    omega
  let walk := SimpleGraph.Walk.ofSupport p hne hc
  have hs : walk.support = p := SimpleGraph.Walk.support_ofSupport hne hc
  refine ⟨_,_,walk,SimpleGraph.Walk.IsPath.mk' (by rw [hs]; exact hp),?_⟩
  intro w
  rw [hs]
  exact List.mem_ofFn.mpr ⟨e.symm w,e.apply_symm_apply w⟩

private theorem max_nontraceable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : ¬Traceable G) :
    ∃ H, G ≤ H ∧ ¬Traceable H ∧ ∀ x y, Hᶜ.Adj x y → Traceable (H ⊔ SimpleGraph.edge x y) := by
  classical
  let es := fun J : SimpleGraph V => (Finset.univ : Finset (Sym2 V)).filter (· ∈ J.edgeSet)
  let C := (Finset.univ : Finset (SimpleGraph V)).filter (fun H => G ≤ H ∧ ¬Traceable H)
  have hc : G ∈ C := by simp [C, ht]
  obtain ⟨H,hH,best⟩ := Finset.exists_max_image C (fun J => (es J).card) ⟨G,hc⟩
  have hh : G ≤ H ∧ ¬Traceable H := (Finset.mem_filter.mp hH).2
  refine ⟨H,hh.1,hh.2,?_⟩
  intro x y hxy
  by_contra hno
  let J := H ⊔ SimpleGraph.edge x y
  have hHJ : H ≤ J := le_sup_left
  have mem : J ∈ C := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1.trans hHJ,hno⟩
  have hle := best J mem
  have in_es (K : SimpleGraph V) (e : Sym2 V) : e ∈ es K ↔ e ∈ K.edgeSet := by
    simp [es]
  have hs : es H ⊆ es J := fun e he => (in_es J e).mpr
    (SimpleGraph.edgeSet_mono hHJ ((in_es H e).mp he))
  have eq := Finset.eq_of_subset_of_card_le hs hle
  have eJ : s(x,y) ∈ es J := by
    apply (in_es J s(x,y)).mpr
    change J.Adj x y
    apply (SimpleGraph.sup_adj _ _ _ _).mpr
    exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hxy.ne⟩)
  rw [← eq] at eJ
  exact ((H.compl_adj x y).mp hxy).2 ((in_es H s(x,y)).mp eJ)

/-- Sharp large-order traceability bound without a matching hypothesis. -/
theorem traceable_of_at_most_two_n_minus_six_missing {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hc : G.Connected) (hn : 9 ≤ Fintype.card V)
    (hm : Gᶜ.edgeFinset.card+6 ≤ 2*Fintype.card V) :
    Traceable G := by
  classical
  by_contra ht
  obtain ⟨H,hGH,hHN,hSat⟩ := max_nontraceable G ht
  have n1 : 1 < Fintype.card V := by omega
  have hcH := hc.mono hGH
  have hHGc : Hᶜ ≤ Gᶜ := by
    intro a b hab
    obtain ⟨hne,hno⟩ := (H.compl_adj a b).mp hab
    exact (G.compl_adj a b).mpr ⟨hne,fun h => hno (hGH h)⟩
  have count := Finset.card_le_card (SimpleGraph.edgeFinset_mono hHGc)
  have he : ∃ a b, Hᶜ.Adj a b := by
    by_contra hh
    apply hHN
    have topH : H = ⊤ := by
      ext a b
      rw [SimpleGraph.top_adj]
      exact ⟨fun h => h.ne, fun hne => by_contra fun hno =>
        hh ⟨a,b,(H.compl_adj a b).mpr ⟨hne,hno⟩⟩⟩
    rw [topH]
    exact top_traceable (by omega)
  have maxbound : ∀ u, Hᶜ.degree u+2 ≤ Fintype.card V := by
    intro u
    obtain ⟨v,huv⟩ := Fintype.exists_ne_of_one_lt_card n1 u
    have hp : 0 < H.degree u := by
      obtain ⟨w⟩ := hcH.preconnected u v
      cases w with
      | nil => exact (huv rfl).elim
      | cons h _ => exact (H.degree_pos_iff_exists_adj u).2 ⟨_,h⟩
    rw [H.degree_compl]
    omega
  have rich : ∀ ⦃a b⦄, Hᶜ.Adj a b → Fintype.card V ≤ Hᶜ.degree a+Hᶜ.degree b := by
    intro a b hab
    let J := H ⊔ SimpleGraph.edge a b
    have only : ∀ x y, J.Adj x y → H.Adj x y ∨ s(x,y)=s(a,b) := by
      intro x y hj
      rcases (SimpleGraph.sup_adj _ _ _ _).mp hj with hh | hh
      · exact Or.inl hh
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hh).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr rfl
        · exact Or.inr Sym2.eq_swap
    have hD : ¬(Fintype.card V ≤ H.degree a+H.degree b+1) :=
      fun hh => hHN (traceable_closure_one only hh (hSat a b hab))
    have ha := H.degree_lt_card_verts a
    have hb := H.degree_lt_card_verts b
    rw [H.degree_compl,H.degree_compl]
    omega
  have lower := complement_bound Hᶜ hn maxbound @rich he
  omega

end SparseOreComplement
#print axioms SparseOreComplement.traceable_of_at_most_two_n_minus_six_missing

namespace SparseOreComplement
open SimpleGraph SimpleGraph.Walk Graffiti189Ore

private theorem index_injective {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (e : p.getVert i = p.getVert j) : i = j := by
  rw [getVert_eq_support_getElem _ hi, getVert_eq_support_getElem _ hj] at e
  exact hp.support_nodup.getElem_inj_iff.mp e

theorem two_leaves_same_neighbor_obstruct {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) {x y u : V} (hne : x ≠ y)
    (hx : ∀ z, G.Adj x z → z = u) (hy : ∀ z, G.Adj y z → z = u) :
    ¬ Traceable G := by
  classical
  rintro ⟨a,b,p,hp,all⟩
  have ll : p.length+1 = Fintype.card V := by
    rw [← length_support,← List.toFinset_card_of_nodup hp.support_nodup]
    rw [Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (all v)),Finset.card_univ]
  have ix (v : V) : ∃ i ≤ p.length, p.getVert i = v := by
    have mem := all v
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem mem
    have hb : i ≤ p.length := by rw [length_support] at hi; omega
    exact ⟨i,hb,(p.getVert_eq_support_getElem hb).trans he⟩
  have ends (v : V) (leaf : ∀ z, G.Adj v z → z = u) {i : ℕ} (hi : i ≤ p.length)
      (e : p.getVert i = v) : i = 0 ∨ i = p.length := by
    by_contra! h
    have lo := p.adj_getVert_succ (i := i-1) (by omega)
    rw [show i-1+1=i by omega,e] at lo
    have up := p.adj_getVert_succ (i := i) (by omega)
    rw [e] at up
    have t1 := leaf _ lo.symm
    have t2 := leaf _ up
    have he := index_injective p hp (i := i-1) (j := i+1) (by omega) (by omega) (t1.trans t2.symm)
    omega
  obtain ⟨i,hi,ei⟩ := ix x
  obtain ⟨j,hj,ej⟩ := ix y
  have ne : i ≠ j := by rintro rfl; exact hne (ei.symm.trans ej)
  have both : (p.getVert 0 = x ∧ p.getVert p.length = y) ∨
      (p.getVert 0 = y ∧ p.getVert p.length = x) := by
    rcases ends x hx hi ei with il | ir <;> rcases ends y hy hj ej with jl | jr
    · omega
    · exact Or.inl ⟨il ▸ ei,jr ▸ ej⟩
    · exact Or.inr ⟨jl ▸ ej,ir ▸ ei⟩
    · omega
  have low := p.adj_getVert_succ (i := 0) (by omega)
  have high := p.adj_getVert_succ (i := p.length-1) (by omega)
  rw [show p.length-1+1=p.length by omega] at high
  have eq : p.getVert 1 = p.getVert (p.length-1) := by
    rcases both with ⟨e0,el⟩ | ⟨e0,el⟩
    · rw [e0] at low
      rw [el] at high
      exact (hx _ low).trans (hy _ high.symm).symm
    · rw [e0] at low
      rw [el] at high
      exact (hy _ low).trans (hx _ high.symm).symm
  have h := index_injective p hp (i := 1) (j := p.length-1) (by omega) (by omega) eq
  omega

def sharpGraph (k : ℕ) : SimpleGraph (Fin (k+4)) where
  Adj x y := x ≠ y ∧ ((2 ≤ x.val ∧ 2 ≤ y.val) ∨ x.val = 2 ∨ y.val = 2)
  symm := by constructor; intro x y h; tauto
  loopless := by constructor; intro x h; exact h.1 rfl

instance sharpGraphDecidable (k : ℕ) : DecidableRel (sharpGraph k).Adj := by
  intro a b
  unfold sharpGraph
  infer_instance

private def L (k : ℕ) : Fin (k+4) := ⟨0,by omega⟩
private def R (k : ℕ) : Fin (k+4) := ⟨1,by omega⟩
private def U (k : ℕ) : Fin (k+4) := ⟨2,by omega⟩

theorem sharpGraph_not_traceable (k : ℕ) : ¬ Traceable (sharpGraph k) := by
  apply two_leaves_same_neighbor_obstruct (x := L k) (y := R k) (u := U k)
  · simp
  · intro h
    have e := congrArg Fin.val h
    simp [L,R] at e
  · intro z hz
    apply Fin.ext
    change z.val = 2
    change L k ≠ z ∧ ((2≤(0:ℕ) ∧ 2≤z.val) ∨ (0:ℕ)=2 ∨ z.val=2) at hz
    omega
  · intro z hz
    apply Fin.ext
    change z.val = 2
    change R k ≠ z ∧ ((2≤(1:ℕ) ∧ 2≤z.val) ∨ (1:ℕ)=2 ∨ z.val=2) at hz
    omega

theorem sharpGraph_connected (k : ℕ) : (sharpGraph k).Connected := by
  refine { preconnected := ?_, nonempty := ⟨U k⟩ }
  intro a b
  have reach (x : Fin (k+4)) : (sharpGraph k).Reachable x (U k) := by
    by_cases h : x=U k
    · rw [h]
    · exact ⟨.cons (show (sharpGraph k).Adj x (U k) from ⟨h,Or.inr (Or.inr rfl)⟩) .nil⟩
  exact (reach a).trans (reach b).symm

private theorem sharp_compl_adj (k : ℕ) (x y : Fin (k+4)) :
    (sharpGraph k)ᶜ.Adj x y ↔
      x ≠ y ∧ x ≠ U k ∧ y ≠ U k ∧ (x = L k ∨ x = R k ∨ y = L k ∨ y = R k) := by
  rw [SimpleGraph.compl_adj]
  change x ≠ y ∧ ¬(x ≠ y ∧ ((2 ≤ x.val ∧ 2 ≤ y.val) ∨ x.val = 2 ∨ y.val = 2)) ↔ _
  have neq_iff (a b : Fin (k+4)) : a ≠ b ↔ a.val ≠ b.val := not_congr Fin.ext_iff
  simp only [neq_iff,Fin.ext_iff]
  change x.val ≠ y.val ∧ ¬(x.val ≠ y.val ∧ ((2 ≤ x.val ∧ 2 ≤ y.val) ∨ x.val = 2 ∨ y.val = 2)) ↔
    x.val ≠ y.val ∧ x.val ≠ 2 ∧ y.val ≠ 2 ∧ (x.val = 0 ∨ x.val = 1 ∨ y.val = 0 ∨ y.val = 1)
  omega

theorem sharpGraph_missing_edges (k : ℕ) :
    (sharpGraph k)ᶜ.edgeFinset.card + 5 = 2*(k+4) := by
  classical
  let H := (sharpGraph k)ᶜ
  let l := L k
  let r := R k
  let u := U k
  have lr : l ≠ r := by
    intro h
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  have lu : l ≠ u := by
    intro h
    exact (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val h)
  have ru : r ≠ u := by
    intro h
    exact (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val h)
  have d (v : Fin (k+4)) (hv : v = l ∨ v = r) (hvu : v ≠ u) : H.degree v = k+2 := by
    have e : H.neighborFinset v = (Finset.univ.erase u).erase v := by
      ext w
      rw [H.mem_neighborFinset, sharp_compl_adj]
      simp only [Finset.mem_erase,Finset.mem_univ ]
      rcases hv with rfl | rfl <;> tauto
    rw [← H.card_neighborFinset_eq_degree, e, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · simp
    · simp
    · simp [hvu]
  have un : H.edgeFinset = H.incidenceFinset l ∪ H.incidenceFinset r := by
    ext z
    induction z using Sym2.ind with
    | h a b =>
      rw [Finset.mem_union, H.mem_incidenceFinset, H.mem_incidenceFinset, H.mem_edgeFinset]
      change H.Adj a b ↔ _
      rw [H.mk'_mem_incidenceSet_iff, H.mk'_mem_incidenceSet_iff, sharp_compl_adj]
      tauto
  have i : H.incidenceFinset l ∩ H.incidenceFinset r = {s(l,r)} := by
    refine Finset.Subset.antisymm (incidence_pair H l r lr) ?_
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    rw [Finset.mem_inter,H.mem_incidenceFinset,H.mem_incidenceFinset,
      H.mk'_mem_incidenceSet_iff,H.mk'_mem_incidenceSet_iff,sharp_compl_adj]
    exact ⟨⟨⟨lr,lu,ru,Or.inl rfl⟩,Or.inl rfl⟩,
      ⟨⟨lr,lu,ru,Or.inl rfl⟩,Or.inr rfl⟩⟩
  have e := Finset.card_union_add_card_inter (H.incidenceFinset l) (H.incidenceFinset r)
  rw [← un,i,Finset.card_singleton,H.card_incidenceFinset_eq_degree,H.card_incidenceFinset_eq_degree,
    d l (Or.inl rfl) lu,d r (Or.inr rfl) ru] at e
  change H.edgeFinset.card+5=2*(k+4)
  omega

end SparseOreComplement
#print axioms SparseOreComplement.sharpGraph_not_traceable
#print axioms SparseOreComplement.sharpGraph_connected
#print axioms SparseOreComplement.sharpGraph_missing_edges
