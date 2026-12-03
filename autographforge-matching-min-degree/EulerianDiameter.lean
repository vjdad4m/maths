import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace EulerianDiameter
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSimpArgs false

omit [Fintype V] [DecidableRel G.Adj] in
private theorem walk_cross {a b : V} (S : Finset V) (w : G.Walk a b)
    (aS : a∈S) (bS : b∉S) : ∃ c∈S,∃ d∉S,G.Adj c d := by
  induction w with
  | nil => exact (bS aS).elim
  | @cons a v b e p ih =>
    by_cases vS : v∈S
    · exact ih vS bS
    · exact ⟨a,aS,v,vS,e⟩

private theorem inside_degree (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v=(G.neighborFinset v.val∩S).card := by
  rw [←card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun w _=>w.val)
  · intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (((G.induce (S : Set V)).mem_neighborFinset _ _).mp hw),w.prop⟩
  · intro a _ b _ e
    exact Subtype.ext e
  · intro w hw
    obtain ⟨h,m⟩ := mem_inter.mp hw
    exact ⟨⟨w,m⟩,((G.induce (S : Set V)).mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp h),rfl⟩

theorem cut_not_unique (evenDeg : ∀ v,Even (G.degree v)) (S : Finset V)
    {a b : V} (ha : a∈S) (hb : b∉S) (e : G.Adj a b)
    (unique : ∀ u∈S,∀ v∉S,G.Adj u v → u=a ∧ v=b) : False := by
  classical
  let J := G.induce (S : Set V)
  let a' : S := ⟨a,ha⟩
  have special (v : S) : (G.neighborFinset v.val \ S) =
      if v=a' then {b} else ∅ := by
    ext x
    by_cases hv : v=a'
    · subst v
      rw [if_pos rfl,mem_singleton]
      constructor
      · intro w
        obtain ⟨p,hx⟩ := mem_sdiff.mp w
        exact (unique a ha x hx ((G.mem_neighborFinset _ _).mp p)).2
      · rintro rfl
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hb⟩
    · rw [if_neg hv]
      constructor
      · intro w
        obtain ⟨p,hx⟩ := mem_sdiff.mp w
        exact (hv (Subtype.ext (unique v.val v.prop x hx ((G.mem_neighborFinset _ _).mp p)).1)).elim
      · exact fun h=>(notMem_empty _ h).elim
  have ee (v : S) : J.degree v + (if v=a' then 1 else 0)=G.degree v.val := by
    have H := card_sdiff_add_card_inter (G.neighborFinset v.val) S
    rw [special v,←inside_degree G S v] at H
    change _ = _ at H
    by_cases hv : v=a' <;> simpa [hv,add_comm] using H
  have odd_iff (v : S) : Odd (J.degree v) ↔ v=a' := by
    obtain ⟨k,hk⟩ := evenDeg v.val
    have eq := ee v
    by_cases h : v=a'
    · simp [h] at eq ⊢
      rw [hk] at eq
      exact ⟨k-1,by omega⟩
    · simp [h] at eq ⊢
      refine ⟨k,?_⟩
      omega
  have count : (univ.filter (fun v => Odd (J.degree v))).card=1 := by
    have E : univ.filter (fun v => Odd (J.degree v))={a'} := by
      ext v
      simp [odd_iff]
    rw [E,card_singleton]
  have parity := J.even_card_odd_degree_vertices
  rw [count] at parity
  exact (by decide : ¬ Even (1:ℕ)) parity

/-- There is no cut of size one. This is the only structural property
used by the distance-layer estimates below. -/
def NoSingletonCut : Prop :=
  ∀ (S : Finset V) {a b : V}, a∈S → b∉S → G.Adj a b →
    (∀ u∈S,∀ v∉S,G.Adj u v → u=a ∧ v=b) → False

theorem even_no_singleton_cut (ev : ∀ v,Even (G.degree v)) : NoSingletonCut G := by
  intro S a b ha hb e h
  exact cut_not_unique G ev S ha hb e h

open scoped Sym2 in
omit [Fintype V] [DecidableRel G.Adj] in
theorem no_bridge_no_singleton_cut
    (nob : ∀ a b,G.Adj a b → ¬G.IsBridge s(a,b)) : NoSingletonCut G := by
  intro S a b ha hb e one
  have nr := nob a b e
  rw [isBridge_iff,not_not] at nr
  obtain ⟨w⟩ := nr
  obtain ⟨u,hu,v,hv,f⟩ := walk_cross (G.deleteEdges {s(a,b)}) S w ha hb
  obtain ⟨g,avoid⟩ := deleteEdges_adj.mp f
  obtain ⟨rfl,rfl⟩ := one u hu v hv g
  exact avoid (Set.mem_singleton _)

noncomputable def ball (x : V) (r : ℕ) : Finset V := univ.filter (fun v=>G.dist x v≤r)
private noncomputable def layer (x : V) (r : ℕ) : Finset V := univ.filter (fun v=>G.dist x v=r)

omit [DecidableRel G.Adj] in
private theorem consecutive_layers {x y : V} (h : G.Reachable x y)
    (cuts : NoSingletonCut G) (r : ℕ) (d : r<G.dist x y) :
    3≤(layer G x r).card+(layer G x (r+1)).card := by
  let S := ball G x r
  have cross (u v : V) (hu : u∈S) (hv : v∉S) (e : G.Adj u v) :
      u∈layer G x r ∧ v∈layer G x (r+1) := by
    have du : G.dist x u≤r := (mem_filter.mp hu).2
    have dv : r<G.dist x v := lt_of_not_ge (fun H=>hv (mem_filter.mpr ⟨mem_univ _,H⟩))
    obtain z|z|z := e.diff_dist_adj (u:=x)
    · omega
    · exact ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    · omega
  obtain ⟨w⟩ := h
  have xS : x∈S := by simp [S,ball]
  have yS : y∉S := fun hv=> (not_le_of_gt d) ((mem_filter.mp hv).2)
  obtain ⟨u,hu,v,hv,e⟩ := walk_cross G S w xS yS
  have ⟨mu,mv⟩ := cross u v hu hv e
  by_contra! less
  have p := card_pos.mpr ⟨u,mu⟩
  have q := card_pos.mpr ⟨v,mv⟩
  obtain ⟨u',eqU⟩ := card_eq_one.mp (show (layer G x r).card=1 by omega)
  obtain ⟨v',eqV⟩ := card_eq_one.mp (show (layer G x (r+1)).card=1 by omega)
  have U : (layer G x r)={u} := by
    rw [eqU,mem_singleton] at mu
    rw [eqU,mu]
  have W : (layer G x (r+1))={v} := by
    rw [eqV,mem_singleton] at mv
    rw [eqV,mv]
  apply cuts S hu hv e
  intro a ha b hb e'
  obtain ⟨al,bl⟩ := cross a b ha hb e'
  rw [U,mem_singleton] at al
  rw [W,mem_singleton] at bl
  exact ⟨al,bl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem ball_zero (conn : G.Connected) (x : V) : ball G x 0={x} := by
  ext v
  simp only [ball,mem_filter,mem_univ,true_and,Nat.le_zero,mem_singleton,(conn x v).dist_eq_zero_iff]
  exact eq_comm

omit [DecidableRel G.Adj] in
private theorem ball_succ (x : V) (r : ℕ) :
    (ball G x (r+1)).card=(ball G x r).card+(layer G x (r+1)).card := by
  have E : ball G x (r+1)=ball G x r ∪ layer G x (r+1) := by
    ext v
    simp only [ball,layer,mem_filter,mem_union,mem_univ,true_and]
    omega
  rw [E,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro v hv h
  have a := (mem_filter.mp hv).2
  have b := (mem_filter.mp h).2
  omega

omit [DecidableRel G.Adj] in
theorem ball_order_of_cut (conn : G.Connected) (cuts : NoSingletonCut G) (x y : V)
    (r : ℕ) : r≤G.dist x y → 3*r+2≤2*(ball G x r).card := by
  induction r using Nat.twoStepInduction with
  | zero => intro _; rw [ball_zero G conn,card_singleton]
  | one =>
    intro h
    have z := consecutive_layers G (conn x y) cuts 0 (by omega)
    have eq : layer G x 0=ball G x 0 := by
      ext v
      simp [layer,ball]
    rw [eq,ball_zero G conn,card_singleton] at z
    have b := ball_succ G x 0
    rw [ball_zero G conn,card_singleton] at b
    change (ball G x 1).card=1+(layer G x 1).card at b
    change 3≤1+(layer G x 1).card at z
    omega
  | more n hn _ =>
    intro nd
    have h := hn (by omega)
    have z := consecutive_layers G (conn x y) cuts (n+1) (by omega)
    have a := ball_succ G x n
    have b := ball_succ G x (n+1)
    change (ball G x (n+2)).card=(ball G x (n+1)).card+(layer G x (n+2)).card at b
    change 3≤(layer G x (n+1)).card+(layer G x (n+2)).card at z
    omega
omit [DecidableRel G.Adj] in
theorem pair_distance_bound_of_cut (conn : G.Connected) (cuts : NoSingletonCut G) (x y : V) :
    3*G.dist x y+2≤2*Fintype.card V := by
  have h := ball_order_of_cut G conn cuts x y _ le_rfl
  have cap := card_le_univ (ball G x (G.dist x y))
  omega

omit [DecidableRel G.Adj] in
theorem diameter_bound_of_cut (conn : G.Connected) (cuts : NoSingletonCut G) :
    3*G.diam+2≤2*Fintype.card V := by
  let _ : Nonempty V := conn.nonempty
  obtain ⟨x,y,h⟩ := G.exists_dist_eq_diam
  rw [←h]
  exact pair_distance_bound_of_cut G conn cuts x y

theorem ball_order (conn : G.Connected) (ev : ∀ v,Even (G.degree v)) (x y : V)
    (r : ℕ) : r≤G.dist x y → 3*r+2≤2*(ball G x r).card :=
  ball_order_of_cut G conn (even_no_singleton_cut G ev) x y r

theorem pair_distance_bound (conn : G.Connected) (ev : ∀ v,Even (G.degree v)) (x y : V) :
    3*G.dist x y+2≤2*Fintype.card V :=
  pair_distance_bound_of_cut G conn (even_no_singleton_cut G ev) x y

theorem row5253 (conn : G.Connected) (ev : ∀ v,Even (G.degree v)) :
    3*G.diam+2≤2*Fintype.card V :=
  diameter_bound_of_cut G conn (even_no_singleton_cut G ev)

#print axioms no_bridge_no_singleton_cut
#print axioms diameter_bound_of_cut
#print axioms row5253
#print axioms cut_not_unique
#print axioms consecutive_layers
end EulerianDiameter
