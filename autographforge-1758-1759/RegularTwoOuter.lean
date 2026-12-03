import OuterDiameterChain
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Exact outer-connected domination in every connected 2-regular graph. -/
namespace CompleteCycle
open Finset SimpleGraph OuterDiameter
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem close_walk {U : Type*} {H : SimpleGraph U}
    (one : ∀ z x y,H.Adj z x→H.Adj z y→x=y) {u v : U} (p : H.Walk u v) : u=v ∨ H.Adj u v := by
  induction p with
  | nil => exact Or.inl rfl
  | cons e _ ih =>
    rcases ih with rfl|r
    · exact Or.inr e
    · exact Or.inl (one _ _ _ e.symm r)

theorem outer_lower (cap : ∀ v,G.degree v≤2) {S : Finset V} (ok : OuterDominates G S) :
    Fintype.card V≤S.card+2 := by
  let T : Finset V := univ\S
  let H := G.induce {x|x∉S}
  have one (z x y : {x : V // x∉S}) (zx : H.Adj z x) (zy : H.Adj z y) : x=y := by
    by_contra ne
    obtain ⟨w,ws,zw⟩ := ok.1 z.val z.prop
    have h : 2<(G.neighborFinset z.val).card := two_lt_card_iff.mpr
      ⟨x.val,y.val,w,(G.mem_neighborFinset _ _).mpr zx,(G.mem_neighborFinset _ _).mpr zy,
       (G.mem_neighborFinset _ _).mpr zw,fun e=>ne (Subtype.ext e),
       fun e=>x.prop (e.symm ▸ ws),fun e=>y.prop (e.symm ▸ ws)⟩
    rw [card_neighborFinset_eq_degree] at h
    exact not_lt_of_ge (cap z.val) h
  have cardT : T.card≤2 := by
    by_contra! h
    obtain ⟨x,y,z,xt,yt,zt,xy,xz,yz⟩ := two_lt_card_iff.mp h
    let a : {x : V // x∉S} := ⟨x,(mem_sdiff.mp xt).2⟩
    let b : {x : V // x∉S} := ⟨y,(mem_sdiff.mp yt).2⟩
    let c : {x : V // x∉S} := ⟨z,(mem_sdiff.mp zt).2⟩
    have ab : H.Adj a b := (close_walk one (ok.2 a b).some).resolve_left
      (fun e=>xy (congrArg Subtype.val e))
    have ac : H.Adj a c := (close_walk one (ok.2 a c).some).resolve_left
      (fun e=>xz (congrArg Subtype.val e))
    exact yz (congrArg Subtype.val (one a b c ab ac))
  have h := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at h
  change T.card+S.card=Fintype.card V at h
  omega

theorem adjacent_pair_complement {a b : V} (ab : G.Adj a b) (deg : ∀ v,G.degree v=2) :
    OuterDominates G (univ\{a,b}) := by
  let S : Finset V := univ\{a,b}
  have outside {x : V} : x∉S ↔ x=a∨x=b := by
    simp only [S,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
    tauto
  have dom (x y : V) (ne : x≠y) (e : G.Adj x y) :
      ∃ z∉({x,y} : Finset V),G.Adj x z := by
    by_contra! h
    have sub : G.neighborFinset x⊆{y} := by
      intro z hz
      have ad := (G.mem_neighborFinset _ _).mp hz
      have also : z∈({x,y} : Finset V) := by by_contra none; exact h z none ad
      simp only [mem_insert,mem_singleton] at also
      exact mem_singleton.mpr (also.resolve_left ad.ne.symm)
    have c := card_le_card sub
    rw [card_neighborFinset_eq_degree,deg,card_singleton] at c
    omega
  refine ⟨?_,?_⟩
  · intro x xout
    rcases outside.mp xout with h|h
    · subst x
      obtain ⟨u,f,g⟩ := dom a b ab.ne ab
      exact ⟨u,mem_sdiff.mpr ⟨mem_univ _,f⟩,g⟩
    · subst x
      obtain ⟨u,f,g⟩ := dom b a ab.ne.symm ab.symm
      have f' : u∉({a,b} : Finset V) := by rwa [pair_comm]
      exact ⟨u,mem_sdiff.mpr ⟨mem_univ _,f'⟩,g⟩
  · let va : {x : V // x∉S} := ⟨a,outside.mpr (Or.inl rfl)⟩
    let vb : {x : V // x∉S} := ⟨b,outside.mpr (Or.inr rfl)⟩
    let H := G.induce {x|x∉S}
    have edge : H.Adj va vb := ab
    have prep (x : {x : V // x∉S}) : H.Reachable x va := by
      rcases outside.mp x.prop with ea|eb
      · have r : x=va := Subtype.ext ea
        exact r ▸ .rfl
      · have r : x=vb := Subtype.ext eb
        exact r ▸ edge.symm.reachable
    change H.Connected
    let _ : Nonempty ↥({x|x∉S} : Set V) := ⟨va⟩
    exact ⟨fun x y=>(prep x).trans (prep y).symm⟩

theorem outer_two_exact (conn : G.Connected) (deg : ∀ v,G.degree v=2) :
    gamma G=Fintype.card V-2 := by
  obtain ⟨a⟩ := conn.nonempty
  have two : (G.neighborFinset a).card=2 := by rw [card_neighborFinset_eq_degree,deg]
  obtain ⟨b,bb⟩ := card_pos.mp (show 0<(G.neighborFinset a).card by omega)
  have ab := (G.mem_neighborFinset _ _).mp bb
  let S : Finset V := univ\{a,b}
  have s : S.card=Fintype.card V-2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_pair ab.ne,card_univ]
  have badSet : Nonempty {n : ℕ // ∃ D : Finset V,OuterDominates G D ∧ D.card=n} :=
    ⟨⟨_,S,adjacent_pair_complement G ab deg,s⟩⟩
  have lower : Fintype.card V-2≤gamma G := by
    have h := Nat.sInf_mem (show {n : ℕ | ∃ D : Finset V,OuterDominates G D ∧ D.card=n}.Nonempty from
      ⟨_,badSet.some.property⟩)
    change ∃ D : Finset V,OuterDominates G D ∧ D.card=gamma G at h
    obtain ⟨D,d,eq⟩ := h
    have lb := outer_lower G (fun x=>(deg x).le) d
    omega
  exact le_antisymm (Nat.sInf_le ⟨S,adjacent_pair_complement G ab deg,s⟩) lower

#print axioms outer_two_exact
end CompleteCycle
