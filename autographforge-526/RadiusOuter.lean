import CographDistances
import OuterCycle
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace RadiusOuter
open Finset SimpleGraph OuterCycle
open scoped ENat
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem radius_le_outer_diameter_two [Nonempty V] (small : G.ediam≤2)
    (existsOuter : ∃ S : Finset V,OuterDominates G S) :
    G.radius≤(outerDomination G : ℕ∞) := by
  let A : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ OuterDominates G D}
  obtain ⟨D,hD⟩ := existsOuter
  obtain ⟨S,hs,hS⟩ := Nat.sInf_mem (s:=A) ⟨_,D,rfl,hD⟩
  change S.card=outerDomination G at hs
  rw [←hs]
  by_cases b : 2≤S.card
  · exact (G.radius_le_ediam.trans small).trans (by exact_mod_cast b)
  · have nz : 0<S.card := by
      obtain ⟨u⟩ := ‹Nonempty V›
      by_cases h : u∈S
      · exact card_pos.mpr ⟨u,h⟩
      · obtain ⟨v,hv,_⟩ := hS.1 u h
        exact card_pos.mpr ⟨v,hv⟩
    have sz : S.card=1 := by omega
    obtain ⟨x,xe⟩ := card_eq_one.mp sz
    have r : G.eccent x≤1 := (G.eccent_le_iff x 1).mpr (fun y=>by
      by_cases h : x=y
      · subst y; simp
      · have out : y∉S := by rw [xe,mem_singleton]; exact Ne.symm h
        obtain ⟨z,hz,e⟩ := hS.1 y out
        rw [xe,mem_singleton] at hz
        subst z
        exact (G.edist_eq_one_iff_adj.mpr e.symm).le)
    simpa [sz] using G.radius_le_eccent.trans r

omit [DecidableRel G.Adj] in
theorem normalized_526 [Nonempty V] (hc : CographDistances.Cograph G)
    (conn : G.Connected) (existsOuter : ∃ S : Finset V,OuterDominates G S) :
    G.radius≤(outerDomination G : ℕ∞) := by
  apply radius_le_outer_diameter_two G _ existsOuter
  apply ediam_le_of_edist_le
  intro u v
  rw [←(conn u v).coe_dist_eq_edist]
  exact_mod_cast CographDistances.finite_dist_le_two hc u v

def InternalEdge : Prop :=
  ∃ x y,G.Adj x y ∧
    (∃ z,z≠y ∧ G.Adj x z) ∧ (∃ w,w≠x ∧ G.Adj y w)

omit [DecidableRel G.Adj] in
private theorem leave_pair (h : InternalEdge G) :
    ∃ S : Finset V,OuterDominates G S ∧ S.card=Fintype.card V-2 := by
  classical
  obtain ⟨x,y,xy,⟨z,zy,xz⟩,w,wx,yw⟩ := h
  let D := (univ : Finset V)\{x,y}
  have o : outside D=({x,y}:Finset V) := by ext v; simp [outside,D]
  have zD : z∈D := mem_sdiff.mpr ⟨mem_univ _,by simp [xz.ne.symm,zy]⟩
  have wD : w∈D := mem_sdiff.mpr ⟨mem_univ _,by simp [yw.ne.symm,wx]⟩
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro a ha
    have ae : a∈({x,y}:Finset V) := o ▸ mem_sdiff.mpr ⟨mem_univ _,ha⟩
    rcases mem_insert.mp ae with rfl|hs
    · exact ⟨z,zD,xz⟩
    · obtain rfl := mem_singleton.mp hs
      exact ⟨w,wD,yw⟩
  · rw [o]
    let W := (({x,y}:Finset V) : Set V)
    let u : W := ⟨x,mem_insert_self _ _⟩
    let v : W := ⟨y,mem_insert_of_mem (mem_singleton_self _)⟩
    have : Nonempty W := ⟨u⟩
    have e : (G.induce W).Adj u v := xy
    have states (a : W) : a=u ∨ a=v := by
      rcases mem_insert.mp a.prop with aa|aa
      · exact Or.inl (Subtype.ext aa)
      · exact Or.inr (Subtype.ext (mem_singleton.mp aa))
    exact ⟨fun a b=>by
      rcases states a with rfl|rfl <;> rcases states b with rfl|rfl
      · exact .rfl
      · exact e.reachable
      · exact e.symm.reachable
      · exact .rfl⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair xy.ne]

omit [DecidableRel G.Adj] in
private theorem pair_forces_internal {D : Finset V}
    (hD : OuterDominates G D) (size : (outside D).card=2) : InternalEdge G := by
  classical
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp size
  have oa : a∈outside D := eq.symm ▸ mem_insert_self _ _
  have ob : b∈outside D := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  let W := ((outside D : Finset V) : Set V)
  let x : W := ⟨a,oa⟩
  let y : W := ⟨b,ob⟩
  have e : (G.induce W).Adj x y := by
    obtain ⟨p⟩ := hD.2 x y
    have len : 0<p.length := by
      by_contra! h
      exact ab (congrArg Subtype.val (p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero h)))
    have h := p.adj_getVert_succ (i:=0) len
    rw [p.getVert_zero] at h
    let z := p.getVert 1
    change (G.induce W).Adj x z at h
    have sz : z.val∈({a,b}:Finset V) := eq ▸ z.prop
    rcases mem_insert.mp sz with l|r
    · exact False.elim (h.ne (Subtype.ext l.symm))
    · have kz : z=y := Subtype.ext (mem_singleton.mp r)
      exact kz ▸ h
  have xD : a∉D := (mem_sdiff.mp oa).2
  have yD : b∉D := (mem_sdiff.mp ob).2
  obtain ⟨z,zd,zx⟩ := hD.1 a xD
  obtain ⟨w,wd,wy⟩ := hD.1 b yD
  exact ⟨a,b,e,⟨z,fun r=>yD (r ▸ zd),zx⟩,w,fun r=>xD (r ▸ wd),wy⟩

omit [DecidableRel G.Adj] in
private theorem leave_one {x y : V} (xy : G.Adj x y) :
    outerDomination G≤Fintype.card V-1 := by
  classical
  let D := (univ : Finset V)\{x}
  have o : outside D={x} := by ext v; simp [outside,D]
  have hD : OuterDominates G D := by
    constructor
    · intro v nv
      have q : v∈outside D := mem_sdiff.mpr ⟨mem_univ _,nv⟩
      rw [o,mem_singleton] at q
      subst v
      exact ⟨y,mem_sdiff.mpr ⟨mem_univ _,by simpa using xy.ne.symm⟩,xy⟩
    · rw [o]
      let W := (({x} : Finset V) : Set V)
      have := (show Nonempty W from ⟨⟨x,mem_singleton_self _⟩⟩)
      exact ⟨fun a b=>by
        have h : a=b := Subtype.ext ((mem_singleton.mp a.prop).trans (mem_singleton.mp b.prop).symm)
        subst b; exact .rfl⟩
  have C : D.card=Fintype.card V-1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_singleton]
  exact Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ OuterDominates G D}) ⟨D,C,hD⟩

instance : Decidable (InternalEdge G) := by unfold InternalEdge; infer_instance

theorem max_degree_two_exact
    (deg : ∀u,G.degree u≤2) (defined : ∃ D : Finset V,OuterDominates G D) :
    outerDomination G=Fintype.card V-(if InternalEdge G then 2 else 1) := by
  classical
  let A : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ OuterDominates G D}
  obtain ⟨D,hD⟩ := defined
  obtain ⟨U,hu,hU⟩ := Nat.sInf_mem (s:=A) ⟨_,D,rfl,hD⟩
  change U.card=outerDomination G at hu
  have C : (outside U).card+U.card=Fintype.card V := by
    simpa [outside] using card_sdiff_add_card_eq_card (subset_univ U)
  have size := outer_complement_at_most_two G deg hU
  by_cases edge : InternalEdge G
  · rw [if_pos edge]
    obtain ⟨P,hP,c⟩ := leave_pair G edge
    have H : outerDomination G≤Fintype.card V-2 := Nat.sInf_le (s:=A) ⟨P,c,hP⟩
    omega
  · rw [if_neg edge]
    have big : (outside U).card≤1 := by
      by_contra! h
      exact edge (pair_forces_internal G hU (by omega))
    obtain ⟨a⟩ := hU.2.nonempty
    obtain ⟨b,_,ef⟩ := hU.1 a.val (mem_sdiff.mp a.prop).2
    have bound := leave_one G ef
    omega

#print axioms normalized_526
#print axioms max_degree_two_exact
end RadiusOuter
