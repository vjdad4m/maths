import CoreProfile
import WalkCollisions

/-!
# Suppressing length-two paths in a graph of minimum possible order

The middle vertex need only have two neighbors in the branch set.
Edges outside these paths are left unused.
-/
namespace Erdos64.Core
open SimpleGraph Finset
noncomputable section
universe u
variable {V : Type u} (G : SimpleGraph V)

def Power :=
  ∃ (e : ℕ) (x : V) (p : G.Walk x x), 2 ≤ e ∧ p.IsCycle ∧ p.length = 2^e

/-- The order-minimality premise, separate from proper subgraph criticality. -/
def Smaller (V : Type u) [Fintype V] : Prop :=
  ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → Power H

variable (s : Finset V)

/-- A middle vertex represents exactly one unordered pair of distinct branches. -/
structure Via (x y : ↥s) (v : V) : Prop where
  apart : x ≠ y
  out : v ∉ s
  first : G.Adj x.val v
  last : G.Adj y.val v
  only : ∀ z : ↥s, G.Adj z.val v → z = x ∨ z = y

def projection : SimpleGraph ↥s where
  Adj x y := ∃ v, Via G s x y v
  symm := by
    rintro x y ⟨v,hv⟩
    exact ⟨v,hv.apart.symm,hv.out,hv.last,hv.first,fun z h => (hv.only z h).symm⟩
  loopless := by
    rintro x ⟨v,hv⟩
    exact hv.apart rfl

variable {G s}

theorem Via.edge {x y a b : ↥s} {v : V} (h : Via G s x y v) (k : Via G s a b v) :
    s(x,y) = s(a,b) := by
  rw [Sym2.eq_iff]
  rcases k.only _ h.first with e | e <;> rcases k.only _ h.last with f | f
  · exact (h.apart (e.trans f.symm)).elim
  · exact Or.inl ⟨e,f⟩
  · exact Or.inr ⟨e,f⟩
  · exact (h.apart (e.trans f.symm)).elim

/-- No restriction on orientations along a projected walk. The two
no-repetition hypotheses control intermediate and branch vertices separately. -/
theorem subdivide {x y : ↥s} (p : (projection G s).Walk x y)
    (he : p.edges.Nodup) (hv : p.support.tail.Nodup) :
    ∃ q : G.Walk x.val y.val, q.length = 2*p.length ∧ q.support.tail.Nodup ∧
      ∀ v ∈ q.support.tail, (∃ z ∈ p.support.tail, (z : ↥s).val = v) ∨
        ∃ a b, s(a,b) ∈ p.edges ∧ Via G s a b v := by
  induction p with
  | nil => exact ⟨.nil,by simp⟩
  | @cons x y z h p ih =>
    rw [Walk.edges_cons,List.nodup_cons] at he
    rw [Walk.support_cons,List.tail_cons,p.support_eq_cons,List.nodup_cons] at hv
    obtain ⟨w,hw⟩ := h
    obtain ⟨q,hl,hn,hm⟩ := ih he.2 hv.2
    have off : w ∉ q.support.tail := by
      intro hh
      rcases hm _ hh with ⟨v,_,rfl⟩ | ⟨a,b,hab,hv'⟩
      · exact hw.out v.property
      · exact he.1 (by rwa [hw.edge hv'])
    have old : y.val ∉ q.support.tail := by
      intro hh
      rcases hm _ hh with ⟨v,hv',eq⟩ | ⟨a,b,_,hv'⟩
      · exact hv.1 ((Subtype.ext eq : v = y) ▸ hv')
      · exact hv'.out y.property
    refine ⟨Walk.cons hw.first (Walk.cons hw.last.symm q),?_,?_,?_⟩
    · rw [Walk.length_cons,Walk.length_cons,Walk.length_cons,hl]; omega
    · rw [Walk.support_cons,List.tail_cons,Walk.support_cons,q.support_eq_cons,
        List.nodup_cons,List.nodup_cons]
      exact ⟨by simp [hw.last.ne.symm,off],old,hn⟩
    intro v hh
    rw [Walk.support_cons,List.tail_cons,Walk.support_cons,q.support_eq_cons,
      List.mem_cons,List.mem_cons] at hh
    rw [Walk.support_cons,List.tail_cons,p.support_eq_cons,Walk.edges_cons]
    rcases hh with rfl | rfl | hh
    · exact Or.inr ⟨x,y,List.mem_cons_self,hw⟩
    · exact Or.inl ⟨y,List.mem_cons_self,rfl⟩
    rcases hm v hh with ⟨b,hb,rfl⟩ | ⟨a,b,hb,hh⟩
    · exact Or.inl ⟨b,List.mem_cons_of_mem _ hb,rfl⟩
    · exact Or.inr ⟨a,b,List.mem_cons_of_mem _ hb,hh⟩

theorem doubled {x : ↥s} {p : (projection G s).Walk x x} (hp : p.IsCycle) :
    ∃ q : G.Walk x.val x.val, q.IsCycle ∧ q.length = 2*p.length := by
  obtain ⟨q,hl,hn,_⟩ := subdivide p hp.edges_nodup hp.support_nodup
  exact ⟨q,Walks.close q (by have := hp.three_le_length; omega) hn,hl⟩

theorem lift_power (hp : Power (projection G s)) : Power G := by
  obtain ⟨e,x,p,he,hc,hl⟩ := hp
  obtain ⟨q,hq,hq'⟩ := doubled hc
  exact ⟨e+1,x.val,q,by omega,hq,by rw [hq',hl,pow_succ']⟩

theorem square {a b x y : V} (ne : a ≠ b) (xy : x ≠ y)
    (ax : G.Adj a x) (bx : G.Adj b x) (ay : G.Adj a y) (by' : G.Adj b y) : Power G := by
  let p := Walk.cons ax (Walk.cons bx.symm (Walk.cons by' (Walk.cons ay.symm .nil)))
  have cyc : p.IsCycle := by
    rw [Walk.cons_isCycle_iff,Walk.isPath_def]
    simp only [Walk.support_cons,Walk.support_nil,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,Walk.edges_cons,Walk.edges_nil,Sym2.eq_iff]
    simp [ax.ne,ax.ne.symm,bx.ne,bx.ne.symm,ay.ne,ay.ne.symm,by'.ne,by'.ne.symm,
      xy,xy.symm,ne,ne.symm]
  exact ⟨2,a,p,le_rfl,cyc,rfl⟩

theorem Via.unique (no : ¬ Power G) {x y : ↥s} {v w : V}
    (h : Via G s x y v) (k : Via G s x y w) : v = w := by
  by_contra ne
  exact no (square (fun e => h.apart (Subtype.ext e)) ne h.first h.last k.first k.last)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def mediators (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (x : V) :=
  (G.neighborFinset x).filter (fun v => v ∉ s ∧ hits G v s = 2)

theorem via_iff {x : ↥s} {v : V} : v ∈ mediators G s x.val ↔ ∃ y, Via G s x y v := by
  rw [mediators,mem_filter,G.mem_neighborFinset]
  constructor
  · rintro ⟨hx,hv,ht⟩
    unfold hits at ht
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < #(G.neighborFinset v ∩ s) by omega) x.val
    have hx' := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx.symm,x.property⟩
    have eq : ({x.val,y} : Finset V) = G.neighborFinset v ∩ s :=
      eq_of_subset_of_card_le (insert_subset hx' (singleton_subset_iff.mpr hy))
        (by simp [ht,ne.symm])
    refine ⟨⟨y,(mem_inter.mp hy).2⟩,fun e => ne (congrArg Subtype.val e.symm),hv,hx,
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm,?_⟩
    intro z hz
    have hm := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz.symm,z.property⟩
    rw [← eq,mem_insert,mem_singleton] at hm
    exact hm.imp Subtype.ext Subtype.ext
  rintro ⟨y,h⟩
  refine ⟨h.first,h.out,?_⟩
  have eq : G.neighborFinset v ∩ s = {x.val,y.val} := by
    ext z
    rw [mem_inter,G.mem_neighborFinset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hz,hs⟩
      exact (h.only ⟨z,hs⟩ hz.symm).imp (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl | rfl)
    · exact ⟨h.first.symm,x.property⟩
    · exact ⟨h.last.symm,y.property⟩
  have ne : x.val ≠ y.val := fun e => h.apart (Subtype.ext e)
  simp [hits,eq,ne]

/-- Two different middle vertices for one unordered pair immediately give a square. -/
theorem degree_projection [DecidableRel (projection G s).Adj] (no : ¬ Power G) (x : ↥s) :
    (projection G s).degree x = #(mediators G s x.val) := by
  have ex (v : V) (hv : v ∈ mediators G s x.val) : ∃ y, Via G s x y v := via_iff.mp hv
  choose f hf using ex
  rw [← card_neighborFinset_eq_degree]
  symm
  refine card_bij f (fun v hv => (mem_neighborFinset _ _ _).mpr ⟨v,hf v hv⟩) ?_ ?_
  · intro v hv w hw eq
    apply Via.unique no (hf v hv)
    rw [eq]
    exact hf w hw
  intro y hy
  obtain ⟨v,hv⟩ := (mem_neighborFinset _ _ _).mp hy
  have hm := via_iff.mpr ⟨y,hv⟩
  exact ⟨v,hm,(hv.only _ (hf v hm).last).resolve_left (hf v hm).apart.symm⟩

/-- Every nonempty proper branch set has a vertex incident to at most two
outside vertices having exactly two neighbors in the set. -/
theorem thin (sm : Smaller V) (no : ¬ Power G) (sn : s.Nonempty) (sp : s ≠ univ) :
    ∃ x ∈ s, #(mediators G s x) ≤ 2 := by
  classical
  by_contra! bad
  obtain ⟨x,hx⟩ := sn
  letI : Nonempty ↥s := ⟨⟨x,hx⟩⟩
  have lt : Fintype.card ↥s < Fintype.card V := by
    rw [Fintype.card_coe,← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr sp)
  apply no
  apply lift_power (s := s)
  apply sm ↥s (projection G s) lt
  apply le_minDegree_of_forall_le_degree
  intro y
  rw [degree_projection no]
  exact bad _ y.property

end
end Erdos64.Core

#print axioms Erdos64.Core.doubled
#print axioms Erdos64.Core.Via.unique
#print axioms Erdos64.Core.degree_projection
#print axioms Erdos64.Core.thin
