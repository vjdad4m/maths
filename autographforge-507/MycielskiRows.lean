import MycielskiGrowth
import BurningUpper
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

namespace MycielskiRows
open Finset SimpleGraph MycielskiGrowth BurningUpper
open scoped ENat

variable {V : Type*}

theorem clique_le_two {G : SimpleGraph V} (tri : TriangleFree G) : G.cliqueNum≤2 := by
  obtain ⟨S,hS⟩ := G.exists_isNClique_cliqueNum
  rw [←hS.card_eq]
  by_contra! gt
  obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := two_lt_card.mp gt
  exact tri x y z (hS.isClique hx hy p) (hS.isClique hx hz q) (hS.isClique hy hz r)

theorem clique_eq_two [Finite V] [DecidableEq V] {G : SimpleGraph V} (tri : TriangleFree G)
    {x y : V} (adj : G.Adj x y) : G.cliqueNum=2 := by
  apply le_antisymm (clique_le_two tri)
  have hc : G.IsClique ({x,y}:Finset V) := by simpa using (fun (_ : x≠y)=>adj)
  have B := hc.card_le_cliqueNum
  rwa [card_pair adj.ne] at B

theorem k4_free {G : SimpleGraph V} (tri : TriangleFree G) : G.CliqueFree 4 := by
  intro S hs
  have gt : 2<S.card := by rw [hs.card_eq]; decide
  obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := two_lt_card.mp gt
  exact tri x y z (hs.isClique hx hy p) (hs.isClique hx hz q) (hs.isClique hy hz r)

theorem family_clique (n : ℕ) : (family n).cliqueNum=2 := by
  classical
  obtain ⟨x,y,e⟩ := family_has_edge n
  exact clique_eq_two (family_trianglefree n) e

private theorem misses_two {G : SimpleGraph V} {u v : V} (e : G.Adj u v)
    (x : Vert V) : ∃ a b : Vert V,a≠b ∧
      ¬(Lift G).edist a x≤1 ∧ ¬(Lift G).edist b x≤1 := by
  rcases x with x|(x|x)
  · refine ⟨shadow x,apex,by simp [shadow,apex],?_,?_⟩
    · change ¬(Lift G).edist (shadow x) (old x)≤1
      rw [edist_le_one_iff_adj_or_eq]
      rintro (f|f)
      · exact G.loopless.irrefl x f
      · simp [old,shadow] at f
    · change ¬(Lift G).edist apex (old x)≤1
      rw [edist_le_one_iff_adj_or_eq]
      rintro (f|f)
      · exact f
      · simp [old,apex] at f
  · have H : ∃ y : V,y≠x := by
      by_cases h : u=x
      · exact ⟨v,h ▸ e.ne.symm⟩
      · exact ⟨u,h⟩
    obtain ⟨y,hy⟩ := H
    refine ⟨old x,shadow y,by simp [old,shadow],?_,?_⟩
    · change ¬(Lift G).edist (old x) (shadow x)≤1
      rw [edist_le_one_iff_adj_or_eq]
      rintro (f|f)
      · exact G.loopless.irrefl x f
      · simp [old,shadow] at f
    · change ¬(Lift G).edist (shadow y) (shadow x)≤1
      rw [edist_le_one_iff_adj_or_eq]
      rintro (f|f)
      · exact f
      · exact hy (Sum.inl.inj (Sum.inr.inj f))
  · cases x
    refine ⟨old u,old v,fun h=>e.ne (Sum.inl.inj h),?_,?_⟩
    all_goals
      change ¬(Lift G).edist (old _) apex≤1
      rw [edist_le_one_iff_adj_or_eq]
      rintro (f|f)
      · exact f
      · simp [old,apex] at f

theorem lift_burning_exact {G : SimpleGraph V} (ni : ∀v,∃w,G.Adj v w)
    (edges : ∃ u v,G.Adj u v) : burning (Lift G)=3 := by
  obtain ⟨u,v,e⟩ := edges
  have x : BurnsIn (Lift G) 3 := burn_from_center ⟨apex,lift_apex_radius ni⟩
  let S : Set ℕ := {b | BurnsIn (Lift G) b}
  have bound : burning (Lift G)≤3 := Nat.sInf_le (s:=S) x
  have y : BurnsIn (Lift G) (burning (Lift G)) :=
    Nat.sInf_mem (s:=S) ⟨3,x⟩
  by_contra neq
  have lt : burning (Lift G)<3 := lt_of_le_of_ne bound neq
  generalize he : burning (Lift G)=k at lt y
  have ks : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases ks with rfl|rfl|rfl
  · obtain ⟨s,Q⟩ := y
    obtain ⟨i,_⟩ := Q apex
    exact Fin.elim0 i
  · obtain ⟨s,Q⟩ := y
    obtain ⟨a,b,ab,ha,hb⟩ := misses_two e (s 0)
    obtain ⟨i,h⟩ := Q a
    have r : i=0 := Fin.eq_zero i
    subst i
    exact ha (h.trans (by decide))
  · obtain ⟨s,Q⟩ := y
    obtain ⟨a,b,ab,ha,hb⟩ := misses_two e (s 0)
    have h1 (z : Vert V) (out : ¬(Lift G).edist z (s 0)≤1) : z=s 1 := by
      obtain ⟨i,h⟩ := Q z
      have hi := i.isLt
      have ei : i = 0 ∨ i = 1 := by
        have o : i.val=0 ∨ i.val=1 := by omega
        exact o.imp Fin.ext Fin.ext
      rcases ei with rfl|rfl
      · exact False.elim (out (h.trans (by decide)))
      · exact (Lift G).edist_eq_zero_iff.mp (le_zero_iff.mp h)
    exact ab ((h1 a ha).trans (h1 b hb).symm)

theorem family_burning (n : ℕ) : burning (family (n+1))=3 :=
  lift_burning_exact (family_no_isolates n) (family_has_edge n)

theorem unbounded_chromatic_clique :
    ∀ n : ℕ, ∃ (m : ℕ) (H : SimpleGraph (Vertices m)), TriangleFree H ∧ H.Connected ∧
      H.cliqueNum=2 ∧ H.chromaticNumber=(n:ℕ∞)+2 := by
  intro n
  exact ⟨n,family n,family_trianglefree n,family_connected n,family_clique n,family_chromatic n⟩

theorem unbounded_chromatic_burning :
    ∀ n : ℕ, ∃ H : SimpleGraph (Vertices (n+1)), TriangleFree H ∧ H.Connected ∧
      burning H=3 ∧ H.chromaticNumber=(n:ℕ∞)+3 := by
  intro n
  exact ⟨family (n+1),family_trianglefree _,family_connected _,family_burning n,
    by rw [family_chromatic,Nat.cast_succ,add_assoc]; rfl⟩

/-- The same 11-vertex Mycielskian refutes normalized rows 270, 507,
and 515. Row 354 gets an exact burning value too. -/
theorem three_rows_counterexample :
    Fintype.card (Vertices 2)=11 ∧ (family 2).Connected ∧ TriangleFree (family 2) ∧
    (family 2).CliqueFree 4 ∧ (family 2).cliqueNum=2 ∧
    (family 2).chromaticNumber=4 ∧ burning (family 2)=3 := by
  refine ⟨?_,family_connected 2,family_trianglefree 2,k4_free (family_trianglefree 2),
    family_clique 2,?_,family_burning 1⟩
  · have e := family_order 2
    exact Nat.add_right_cancel (e.trans (show 3*2^2=11+1 by decide))
  · rw [family_chromatic]
    decide

#print axioms three_rows_counterexample

/-- In a triangle-free graph, a total-dominating set is a palette: assign
each vertex one neighboring seed. An edge never has equally labeled ends. -/
theorem colorable_of_total_domination {G : SimpleGraph V} (tri : TriangleFree G)
    {S : Finset V} (total : ∀ v,∃ x∈S,G.Adj v x) : G.Colorable S.card := by
  classical
  choose x hx ha using total
  let C : G.Coloring S := Coloring.mk (fun v=>⟨x v,hx v⟩) (by
    intro u v e eq
    have xv : x u=x v := congrArg Subtype.val eq
    exact tri u v (x u) e (ha u) (xv.symm ▸ ha v))
  simpa using C.colorable

def TotalDominates (G : SimpleGraph V) (S : Finset V) : Prop := ∀ v,∃ x∈S,G.Adj v x
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ S : Finset V,S.card=m ∧ TotalDominates G S}

theorem normalized_290 {G : SimpleGraph V} (tri : TriangleFree G)
    (h : ∃ S : Finset V,TotalDominates G S) :
    G.chromaticNumber≤(totalDominationNumber G : ℕ∞) := by
  let M : Set ℕ := {m | ∃ S : Finset V,S.card=m ∧ TotalDominates G S}
  obtain ⟨U,hU⟩ := h
  obtain ⟨S,hS,hT⟩ := Nat.sInf_mem (s:=M) ⟨U.card,U,rfl,hU⟩
  have c := (colorable_of_total_domination tri hT).chromaticNumber_le
  change S.card=totalDominationNumber G at hS
  rwa [hS] at c

#print axioms clique_eq_two
#print axioms k4_free
#print axioms unbounded_chromatic_clique
#print axioms unbounded_chromatic_burning
#print axioms normalized_290
end MycielskiRows
