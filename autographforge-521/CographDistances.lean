import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Any finite distance in a cograph is at most two. This yields the
catalogued diameter and triameter bounds, with precise equality at six. -/
namespace CographDistances
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def Cograph (G : SimpleGraph V) : Prop :=
  ∀ a b c d,G.Adj a b → G.Adj b c → G.Adj c d →
    ¬G.Adj a c → ¬G.Adj b d → G.Adj a d

private theorem index_gap {u v : V} (p : G.Walk u v) (hp : p.length=G.dist u v)
    {i j : ℕ} (hj : j≤p.length) (e : G.Adj (p.getVert i) (p.getVert j)) :
    j ≤ i + 1 := by
  let w := (p.take i).append (Walk.cons e (p.drop j))
  have b := G.dist_le w
  simp only [← hp,show w=(p.take i).append (Walk.cons e (p.drop j)) by rfl,
    Walk.length_append,Walk.take_length,Walk.length_cons,Walk.drop_length] at b
  omega

theorem finite_dist_le_two (hc : Cograph G) (a b : V) : G.dist a b≤2 := by
  classical
  by_cases r : G.Reachable a b
  · obtain ⟨p,hp⟩ := r.exists_walk_length_eq_dist
    by_contra hb
    have length : 3≤p.length := by omega
    have f₀ := p.adj_getVert_succ (i:=0) (by omega)
    have f₁ := p.adj_getVert_succ (i:=1) (by omega)
    have f₂ := p.adj_getVert_succ (i:=2) (by omega)
    have g₀ : ¬G.Adj (p.getVert 0) (p.getVert 2) := fun h=>by
      have := index_gap p hp (by omega) h
      omega
    have g₁ : ¬G.Adj (p.getVert 1) (p.getVert 3) := fun h=>by
      have := index_gap p hp length h
      omega
    have e : G.Adj (p.getVert 0) (p.getVert 3) := hc _ _ _ _ f₀ f₁ f₂ g₀ g₁
    have := index_gap p hp length e
    omega
  · rw [G.dist_eq_zero_of_not_reachable r]
    omega

private theorem clique_two [Finite V] {a b : V} (e : G.Adj a b) : 2≤G.cliqueNum := by
  classical
  have E : G.IsClique (↑({a,b}:Finset V)) := by
    simpa only [Finset.coe_insert,Finset.coe_singleton] using
      (isClique_pair.mpr (fun _=>e) : G.IsClique ({a,b}:Set V))
  have h := E.card_le_cliqueNum
  rw [card_pair e.ne] at h
  exact h

theorem diameter_bound [Finite V] [Nontrivial V] (hc : Cograph G) (hconn : G.Connected) :
    G.ediam≤G.cliqueNum := by
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b,e⟩ := hconn.preconnected.exists_adj_of_nontrivial a
  apply ediam_le_of_edist_le
  intro u v
  have K := finite_dist_le_two hc u v
  have ee : G.edist u v = (G.dist u v:ℕ∞) := by
    exact (hconn u v).coe_dist_eq_edist.symm
  rw [ee]
  exact_mod_cast K.trans (clique_two e)

noncomputable def triScore (G : SimpleGraph V) (x y z : V) : ℕ :=
  G.dist x y + G.dist y z + G.dist x z

noncomputable def triameter (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ x y z, triScore G x y z=n}

private theorem tri_score_bound (hc : Cograph G) (x y z : V) : triScore G x y z≤6 := by
  unfold triScore
  have a := finite_dist_le_two hc x y
  have b := finite_dist_le_two hc y z
  have c := finite_dist_le_two hc x z
  omega

private theorem tri_upper (hc : Cograph G) : BddAbove {n | ∃ x y z, triScore G x y z=n} := by
  refine ⟨6,?_⟩
  rintro n ⟨x,y,z,rfl⟩
  exact tri_score_bound hc x y z

theorem triameter_le_six [Nonempty V] (hc : Cograph G) : triameter G≤6 := by
  obtain ⟨x⟩ := ‹Nonempty V›
  apply csSup_le (s:={n | ∃ x y z, triScore G x y z=n}) ⟨_,x,x,x,rfl⟩
  rintro n ⟨a,b,c,rfl⟩
  exact tri_score_bound hc a b c

theorem triameter_le_three_clique [Nontrivial V] [Finite V]
    (hc : Cograph G) (hconn : G.Connected) : triameter G≤3*G.cliqueNum := by
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b,e⟩ := hconn.preconnected.exists_adj_of_nontrivial a
  have T := triameter_le_six hc
  have K := clique_two e
  omega

private theorem dist_two_iff {a b : V} (hc : Cograph G) (hconn : G.Connected) :
    G.dist a b=2 ↔ a≠b ∧ ¬G.Adj a b := by
  have H := finite_dist_le_two hc a b
  have ze := hconn.dist_eq_zero_iff (u:=a) (v:=b)
  have oe := G.dist_eq_one_iff_adj (u:=a) (v:=b)
  constructor
  · intro d
    refine ⟨fun h=>by have z := ze.mpr h; omega,fun h=>by have z := oe.mpr h; omega⟩
  · rintro ⟨h₁,h₂⟩
    have z : G.dist a b≠0 := fun h=>h₁ (ze.mp h)
    have o : G.dist a b≠1 := fun h=>h₂ (oe.mp h)
    omega

theorem triameter_eq_six_iff (hc : Cograph G) (hconn : G.Connected) :
    triameter G=6 ↔ ∃ a b c, a≠b ∧ b≠c ∧ a≠c ∧
      ¬G.Adj a b ∧ ¬G.Adj b c ∧ ¬G.Adj a c := by
  let _ : Nonempty V := hconn.nonempty
  have U := triameter_le_six hc
  constructor
  · intro h
    obtain ⟨x⟩ := hconn.nonempty
    obtain ⟨a,b,c,he⟩ : ∃ a b c,triScore G a b c=triameter G :=
      Nat.sSup_mem (s:={n | ∃ x y z,triScore G x y z=n}) ⟨_,x,x,x,rfl⟩ (tri_upper hc)
    rw [h] at he
    unfold triScore at he
    have e₁ := finite_dist_le_two hc a b
    have e₂ := finite_dist_le_two hc b c
    have e₃ := finite_dist_le_two hc a c
    have p := (dist_two_iff hc hconn (a:=a) (b:=b)).mp (by omega)
    have q := (dist_two_iff hc hconn (a:=b) (b:=c)).mp (by omega)
    have r := (dist_two_iff hc hconn (a:=a) (b:=c)).mp (by omega)
    exact ⟨a,b,c,p.1,q.1,r.1,p.2,q.2,r.2⟩
  · rintro ⟨a,b,c,h₁,h₂,h₃,e₁,e₂,e₃⟩
    have he : triScore G a b c=6 := by
      unfold triScore
      rw [(dist_two_iff hc hconn).mpr ⟨h₁,e₁⟩,
          (dist_two_iff hc hconn).mpr ⟨h₂,e₂⟩,
          (dist_two_iff hc hconn).mpr ⟨h₃,e₃⟩]
    exact le_antisymm U (le_csSup (tri_upper hc) ⟨a,b,c,he⟩)

private theorem opposite_color_adj (hc : Cograph G) (hconn : G.Connected)
    (col : V→Bool) (proper : ∀ a b,G.Adj a b → col a≠col b) {a b : V}
    (hne : col a≠col b) : G.Adj a b := by
  by_contra hb
  have ne : a≠b := fun r=>hne (congrArg col r)
  have length : G.dist a b=2 := (dist_two_iff hc hconn).mpr ⟨ne,hb⟩
  obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist a b
  have e₀ := p.adj_getVert_succ (i:=0) (by omega)
  have e₁ := p.adj_getVert_succ (i:=1) (by omega)
  have h₀ : p.getVert 0=a := p.getVert_zero
  have h₂ : p.getVert 2=b := by rw [← length,←hp,p.getVert_length]
  have e₀' : G.Adj a (p.getVert 1) := by simpa only [h₀,Nat.zero_add] using e₀
  have e₁' : G.Adj (p.getVert 1) b := by simpa only [show 1+1=2 by decide,h₂] using e₁
  have N₀ := proper _ _ e₀'
  have N₁ := proper _ _ e₁'
  cases ea : col a <;> cases em : col (p.getVert 1) <;> cases eb : col b <;> simp_all

theorem connected_bipartite_cograph_has_total_pair [Nontrivial V]
    (hc : Cograph G) (hconn : G.Connected)
    (bip : ∃ c : V→Bool,∀ u v,G.Adj u v → c u≠c v) :
    ∃ a b,G.Adj a b ∧ ∀ v,G.Adj a v ∨ G.Adj b v := by
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨b,e⟩ := hconn.preconnected.exists_adj_of_nontrivial a
  obtain ⟨c,hc'⟩ := bip
  have H : ∀ {a b}, c a≠c b → G.Adj a b := fun {_ _} => opposite_color_adj hc hconn c hc'
  refine ⟨a,b,e,fun v=>?_⟩
  by_cases q : c a=c v
  · exact Or.inr (H (q ▸ (hc' a b e).symm))
  · exact Or.inl (H q)

def Roman (G : SimpleGraph V) (f : V→ℕ) : Prop :=
  (∀ v,f v≤2) ∧ ∀ v,f v=0 → ∃ w,G.Adj w v ∧ f w=2

private theorem roman_pos_if_no_two {f : V→ℕ} (h : Roman G f)
    (hn : ¬∃ v,f v=2) : ∀ v,1≤f v := by
  intro v
  by_contra hl
  have z : f v=0 := by omega
  obtain ⟨w,_,hw⟩ := h.2 v z
  exact hn ⟨w,hw⟩

private theorem roman_min_two [Fintype V] [Nontrivial V] {f : V→ℕ}
    (h : Roman G f) : 2≤∑ v,f v := by
  by_cases e : ∃ v,f v=2
  · obtain ⟨v,hv⟩ := e
    rw [← hv]
    exact single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ v)
  · have H := Fintype.one_lt_card (α:=V)
    calc
      2 ≤ Fintype.card V := by omega
      _ = ∑ _v : V,1 := by simp
      _ ≤ _ := sum_le_sum fun v _=>roman_pos_if_no_two h e v

private theorem neighbor_eq_erase_of_full_degree [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {a : V} (h : G.degree a=Fintype.card V-1) :
    G.neighborFinset a = univ.erase a := by
  have sub : G.neighborFinset a ⊆ (univ : Finset V).erase a := by
    intro x hx
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hx).ne.symm,mem_univ _⟩
  have e : (G.neighborFinset a).card=((univ : Finset V).erase a).card := by
    rw [card_neighborFinset_eq_degree,h,card_erase_of_mem (mem_univ _),card_univ]
  exact eq_of_subset_of_card_le sub e.ge

theorem normalized_1143 [Fintype V] [DecidableEq V] [Nontrivial V]
    [DecidableRel G.Adj] (hc : Cograph G) (conn : G.Connected)
    {d : ℕ} (reg : ∀ a,G.degree a=d) {f : V→ℕ} (hf : Roman G f) :
    G.diam+1≤∑ v,f v := by
  have h₂ := roman_min_two hf
  obtain ⟨a,b,e⟩ := G.exists_dist_eq_diam
  have bd : G.diam≤2 := e ▸ finite_dist_le_two hc a b
  by_cases small : G.diam≤1
  · omega
  have diam : G.diam=2 := by omega
  have noncomplete : G≠⊤ := by
    intro h
    rw [h,diam_top] at diam
    omega
  by_contra few
  have fs : (∑ v,f v)≤2 := by omega
  by_cases htwo : ∃ v,f v=2
  · obtain ⟨u,hu⟩ := htwo
    have H (v : V) (hne : u≠v) : f v=0 := by
      have hh : ({u,v}:Finset V)⊆univ := subset_univ _
      have le := sum_le_sum_of_subset_of_nonneg (f:=f) hh (fun _ _ _=>Nat.zero_le _)
      rw [sum_pair hne,hu] at le
      omega
    have U : (G.neighborFinset u)=(univ : Finset V).erase u := by
      ext z
      rw [G.mem_neighborFinset,mem_erase]
      constructor
      · intro adj
        exact ⟨adj.ne.symm,mem_univ _⟩
      · rintro ⟨hz,_⟩
        obtain ⟨v,ev,vtwo⟩ := hf.2 z (H z hz.symm)
        have eq : v=u := by
          by_contra hv
          have z := H v (Ne.symm hv)
          omega
        exact eq ▸ ev
    have hd : G.degree u=Fintype.card V-1 := by
      rw [←card_neighborFinset_eq_degree,U,card_erase_of_mem (mem_univ _),card_univ]
    apply noncomplete
    ext x y
    constructor
    · intro adj; exact adj.ne
    · intro ne
      have k : G.degree x=Fintype.card V-1 := (reg x).trans ((reg u).symm.trans hd)
      exact (G.mem_neighborFinset _ _).mp
        ((neighbor_eq_erase_of_full_degree k).symm ▸ mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
  · have hpos := roman_pos_if_no_two hf htwo
    have a1 : a≠b ∧ ¬G.Adj a b := (dist_two_iff hc conn).mp (e.trans diam)
    obtain ⟨c,adj⟩ := conn.preconnected.exists_adj_of_nontrivial a
    have cab : c≠b := fun h=>a1.2 (h ▸ adj)
    have N : 2<Fintype.card V := by
      rw [←card_univ]
      exact two_lt_card_iff.mpr ⟨a,b,c,mem_univ _,mem_univ _,mem_univ _,a1.1,adj.ne,cab.symm⟩
    have S : Fintype.card V ≤ ∑ v,f v := by
      calc
        _ = ∑ _v : V,1 := by simp
        _ ≤ _ := sum_le_sum fun v _=>hpos v
    omega

#print axioms connected_bipartite_cograph_has_total_pair
#print axioms normalized_1143
#print axioms diameter_bound
#print axioms triameter_le_three_clique
#print axioms triameter_eq_six_iff
end CographDistances
