import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Degree accounting for a single region of a triangle-free cubic graph. -/
namespace CubicLocalCut
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def boundary (s : Finset V) (x : V) : Finset V := G.neighborFinset x \ s
def crossing (s : Finset V) : ℕ := ∑ x∈s,(boundary G s x).card

private def inside (s : Finset V) : SimpleGraph V where
  Adj a b := a∈s ∧ b∈s ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.2.2⟩

private instance decInside (s : Finset V) : DecidableRel (inside G s).Adj := fun a b =>
  inferInstanceAs (Decidable (a∈s ∧ b∈s ∧ G.Adj a b))

private theorem inside_neighbors (s : Finset V) (x : V) (hx : x∈s) :
    (inside G s).neighborFinset x=(G.neighborFinset x)∩s := by
  ext y
  rw [mem_neighborFinset,mem_inter,mem_neighborFinset]
  change (x∈s ∧ y∈s ∧ G.Adj x y) ↔ G.Adj x y ∧ y∈s
  simp [hx,and_comm]

private theorem inside_zero (s : Finset V) (x : V) (hx : x∉s) : (inside G s).degree x=0 := by
  rw [← card_neighborFinset_eq_degree]
  have e : (inside G s).neighborFinset x=∅ := by
    ext y
    rw [mem_neighborFinset]
    change (x∈s ∧ y∈s ∧ G.Adj x y) ↔ y∈(∅ : Finset V)
    simp [hx]
  rw [e,card_empty]

private theorem per_vertex (s : Finset V) {x : V} (hx : x∈s) :
    (boundary G s x).card + (inside G s).degree x=G.degree x := by
  rw [← card_neighborFinset_eq_degree,inside_neighbors G s x hx,← card_neighborFinset_eq_degree G]
  exact card_sdiff_add_card_inter _ _

theorem crossing_parity (hG : ∀ x,G.degree x=3) (s : Finset V) :
    crossing G s + 2*(inside G s).edgeFinset.card = 3*s.card := by
  have H : ∑ x∈s,(inside G s).degree x=∑ x : V,(inside G s).degree x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    exact inside_zero G s x hx
  calc
    _ = crossing G s + ∑ x∈s,(inside G s).degree x := by
      rw [H,(inside G s).sum_degrees_eq_twice_card_edges]
    _ = ∑ x∈s,((boundary G s x).card + (inside G s).degree x) := by
      rw [crossing,sum_add_distrib]
    _ = 3*s.card := by
      simp only [sum_congr rfl (fun x hx=>per_vertex G s hx),hG,sum_const,smul_eq_mul,Nat.mul_comm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem closure_reachable (s : Finset V)
    (closed : ∀ x∈s,∀ y,G.Adj x y → y∈s)
    {a b : V} (p : G.Walk a b) (ha : a∈s) : b∈s := by
  induction p with
  | nil => exact ha
  | @cons u v w e _ ih => exact ih (closed _ ha _ e)

theorem crossing_pos (cg : G.Connected) {s : Finset V} (hn : s.Nonempty)
    (proper : s≠univ) : 0<crossing G s := by
  classical
  by_contra! h
  have zero : crossing G s=0 := Nat.eq_zero_of_le_zero h
  obtain ⟨a,ha⟩ := hn
  have closed (x : V) (hx : x∈s) (y : V) (adj : G.Adj x y) : y∈s := by
    by_contra hy
    have mem : y∈boundary G s x := mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr adj,hy⟩
    have p := card_pos.mpr ⟨y,mem⟩
    have b : (boundary G s x).card≤crossing G s :=
      single_le_sum (f:=fun a=>(boundary G s a).card) (fun _ _=>Nat.zero_le _) hx
    omega
  apply proper
  exact eq_univ_of_forall (fun x=>closure_reachable G s closed (cg a x).some ha)

theorem crossing_odd (hG : ∀ x,G.degree x=3) {s : Finset V}
    (ho : Odd s.card) : Odd (crossing G s) := by
  obtain ⟨k,hk⟩ := ho
  have H := crossing_parity G hG s
  exact ⟨crossing G s / 2,by omega⟩

open scoped Sym2 in
theorem single_crossing_is_bridge {s : Finset V} (h1 : crossing G s=1) :
    ∃ a∈s, ∃ b∉s, G.Adj a b ∧ G.IsBridge s(a,b) ∧
      ∀ x∈s,∀ y∉s,G.Adj x y → x=a ∧ y=b := by
  classical
  have exists_a : ∃ a∈s,0<(boundary G s a).card := by
    by_contra! h
    have Z : crossing G s=0 :=
      sum_eq_zero fun x hx=>Nat.eq_zero_of_le_zero (h x hx)
    omega
  obtain ⟨a,ha,hp⟩ := exists_a
  have B : (boundary G s a).card=1 := by
    have u : (boundary G s a).card≤crossing G s :=
      single_le_sum (f:=fun a=>(boundary G s a).card) (fun _ _=>Nat.zero_le _) ha
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp B
  have spec : b∈boundary G s a := by rw [hb]; simp
  have ab := (G.mem_neighborFinset a b).mp (mem_sdiff.mp spec).1
  have bout := (mem_sdiff.mp spec).2
  have unique (x : V) (xs : x∈s) (y : V) (ys : y∉s) (e : G.Adj x y) :
      x=a ∧ y=b := by
    have ym : y∈boundary G s x := mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr e,ys⟩
    by_cases eq : x=a
    · subst x
      rw [hb,mem_singleton] at ym
      exact ⟨rfl,ym⟩
    · have xp : x∈s.erase a := mem_erase.mpr ⟨eq,xs⟩
      have u : (boundary G s x).card≤∑ v∈s.erase a,(boundary G s v).card :=
        single_le_sum (f:=fun x=>(boundary G s x).card) (fun _ _=>Nat.zero_le _) xp
      have base := sum_erase_add (f:=fun x=>(boundary G s x).card) s ha
      change _ + _ = crossing G s at base
      have e := card_pos.mpr ⟨y,ym⟩
      omega
  refine ⟨a,ha,b,bout,ab,?_,unique⟩
  rw [isBridge_iff]
  intro reach
  apply bout
  apply closure_reachable (G:=G.deleteEdges {s(a,b)}) s _ reach.some ha
  intro x xs y xy
  by_contra ys
  have M := SimpleGraph.deleteEdges_adj.mp xy
  obtain ⟨rfl,rfl⟩ := unique x xs y ys M.1
  exact M.2 (by simp)

theorem seven_of_single_crossing (hG : ∀ x,G.degree x=3)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    {s : Finset V} (ho : Odd s.card) (h1 : crossing G s=1) : 7≤s.card := by
  classical
  have exists_b : ∃ b∈s,0<(boundary G s b).card := by
    by_contra! h
    have Z : crossing G s=0 := by
      unfold crossing
      exact sum_eq_zero fun x hx=>Nat.eq_zero_of_le_zero (h x hx)
    omega
  obtain ⟨b,hb,hp⟩ := exists_b
  have B : (boundary G s b).card=1 := by
    have u : (boundary G s b).card≤crossing G s :=
      single_le_sum (f:=fun a=>(boundary G s a).card) (fun _ _=>Nat.zero_le _) hb
    omega
  have zb {x : V} (hx : x∈s) (xn : x≠b) : (boundary G s x).card=0 := by
    have xb : x∈s.erase b := mem_erase.mpr ⟨xn,hx⟩
    have u : (boundary G s x).card≤∑ v∈s.erase b,(boundary G s v).card :=
      single_le_sum (f:=fun a=>(boundary G s a).card) (fun _ _=>Nat.zero_le _) xb
    have e := sum_erase_add (f:=fun a=>(boundary G s a).card) s hb
    change _ + _ = crossing G s at e
    omega
  have db : (inside G s).degree b=2 := by
    have e := per_vertex G s hb
    rw [hG] at e
    omega
  have d3 {x : V} (hx : x∈s) (xn : x≠b) :
      (inside G s).degree x=3 := by
    have e := per_vertex G s hx
    rw [zb hx xn,hG] at e
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((inside G s).neighborFinset b).card by
    rw [card_neighborFinset_eq_degree,db]; decide)
  have bv : (inside G s).Adj b v := ((inside G s).mem_neighborFinset b v).mp hv
  have vS : v∈s := bv.2.1
  let Nv := (inside G s).neighborFinset v
  have cdv : Nv.card=3 := (card_neighborFinset_eq_degree _ _).trans (d3 vS bv.ne.symm)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(Nv.erase b).card by
    have h := card_erase_add_one (((inside G s).mem_neighborFinset v b).mpr bv.symm)
    change (Nv.erase b).card+1=Nv.card at h
    omega)
  obtain ⟨wn,wv⟩ := mem_erase.mp hw
  have vw : (inside G s).Adj v w := ((inside G s).mem_neighborFinset v w).mp wv
  have wS : w∈s := vw.2.1
  let Nw := (inside G s).neighborFinset w
  have cdw : Nw.card=3 := (card_neighborFinset_eq_degree _ _).trans (d3 wS wn)
  have D : Disjoint Nv Nw := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have vx : (inside G s).Adj v x := ((inside G s).mem_neighborFinset v x).mp hx
    have wx : (inside G s).Adj w x := ((inside G s).mem_neighborFinset w x).mp hy
    exact tri v w x vw.2.2 vx.2.2 wx.2.2
  have sub : Nv∪Nw⊆s := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (((inside G s).mem_neighborFinset v x).mp hx).2.1
    · exact (((inside G s).mem_neighborFinset w x).mp hx).2.1
  have lower := card_le_card sub
  rw [card_union_of_disjoint D,cdv,cdw] at lower
  rcases ho with ⟨k,hk⟩
  omega

private theorem inside_degree_induce {s : Finset V} (x : s) :
    (inside G s).degree x.val=(G.induce (s : Set V)).degree x := by
  classical
  have E : (((G.induce (s : Set V)).neighborFinset x).image Subtype.val) =
      (G.neighborFinset x.val)∩s := by
    ext y
    rw [mem_image,mem_inter,mem_neighborFinset]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨((G.induce (s : Set V)).mem_neighborFinset x u).mp hu,u.prop⟩
    · rintro ⟨a,m⟩
      exact ⟨⟨y,m⟩,((G.induce (s : Set V)).mem_neighborFinset x ⟨y,m⟩).mpr a,rfl⟩
  have C := congrArg Finset.card E
  rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree,
    ←inside_neighbors G s x.val x.prop,card_neighborFinset_eq_degree] at C
  exact C.symm

/-- A cubic cut of size one leaves exactly one degree-two vertex in the
induced graph, and every other vertex keeps all three neighbors. -/
theorem one_edge_degree_profile (hG : ∀ x,G.degree x=3)
    {s : Finset V} (h1 : crossing G s=1) :
    ∃ b : s,∀ a : s,(G.induce (s : Set V)).degree a=if a=b then 2 else 3 := by
  classical
  have exists_b : ∃ b∈s,0<(boundary G s b).card := by
    by_contra! h
    have Z : crossing G s=0 := by
      unfold crossing
      exact sum_eq_zero fun x hx=>Nat.eq_zero_of_le_zero (h x hx)
    omega
  obtain ⟨b,hb,hp⟩ := exists_b
  have B : (boundary G s b).card=1 := by
    have u : (boundary G s b).card≤crossing G s :=
      single_le_sum (f:=fun a=>(boundary G s a).card) (fun _ _=>Nat.zero_le _) hb
    omega
  have zb {x : V} (hx : x∈s) (xn : x≠b) : (boundary G s x).card=0 := by
    have xb : x∈s.erase b := mem_erase.mpr ⟨xn,hx⟩
    have u : (boundary G s x).card≤∑ v∈s.erase b,(boundary G s v).card :=
      single_le_sum (f:=fun a=>(boundary G s a).card) (fun _ _=>Nat.zero_le _) xb
    have e := sum_erase_add (f:=fun a=>(boundary G s a).card) s hb
    change _ + _ = crossing G s at e
    omega
  refine ⟨⟨b,hb⟩,?_⟩
  intro a
  rw [←inside_degree_induce]
  have e := per_vertex G s a.prop
  rw [hG] at e
  by_cases eq : a.val=b
  · have eq' : a=⟨b,hb⟩ := Subtype.ext eq
    rw [if_pos eq']
    rw [eq,B] at e
    have r : (inside G s).degree a.val=(inside G s).degree b := congrArg (fun v => (inside G s).degree v) eq
    omega
  · have ne : a≠⟨b,hb⟩ := fun p=>eq (congrArg Subtype.val p)
    rw [if_neg ne]
    rw [zb a.prop eq] at e
    omega

#print axioms one_edge_degree_profile
#print axioms crossing_parity
#print axioms seven_of_single_crossing
end CubicLocalCut

namespace CubicLocalCut
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Without triangle-freeness an odd side of a cubic single-edge cut
still needs at least five vertices. -/
theorem five_of_single_crossing (hG : ∀ x,G.degree x=3)
    {s : Finset V} (ho : Odd s.card) (h1 : crossing G s=1) : 5≤s.card := by
  classical
  obtain ⟨a,ha,y,hy,ay,_,unique⟩ := single_crossing_is_bridge G h1
  have B : boundary G s a={y} := by
    ext z
    simp only [boundary,mem_sdiff,mem_neighborFinset,mem_singleton]
    exact ⟨fun h=>(unique a ha z h.2 h.1).2,fun e=>e.symm ▸ ⟨ay,hy⟩⟩
  have da := per_vertex G s ha
  rw [B,card_singleton,hG] at da
  have hp : (inside G s).neighborFinset a ≠ ∅ := by
    intro e
    rw [←card_neighborFinset_eq_degree,e,card_empty] at da
    omega
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr hp
  have ab := ((inside G s).mem_neighborFinset a b).mp hb
  have sub : G.neighborFinset b⊆s.erase b := by
    intro x hx
    have e := (G.mem_neighborFinset b x).mp hx
    refine mem_erase.mpr ⟨e.ne.symm,?_⟩
    by_contra h
    exact ab.ne ((unique b ab.2.1 x h e).1.symm)
  have bound := card_le_card sub
  rw [card_neighborFinset_eq_degree,hG,card_erase_of_mem ab.2.1] at bound
  obtain ⟨k,hk⟩ := ho
  omega

#print axioms five_of_single_crossing
end CubicLocalCut
