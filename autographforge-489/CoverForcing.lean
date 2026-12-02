import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! A cover with independent complementary side and at most two neighbors
per support on that side can be turned into a zero-forcing set by balanced swaps. -/
namespace CoverForcing
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def Can (G : SimpleGraph V) (W : Finset V) (s u : V) : Prop :=
  s ∉ W ∧ u ∈ W ∧ G.Adj s u ∧ ∀ v ∈ W, G.Adj s v → v = u

inductive Trace (G : SimpleGraph V) : Finset V → Prop
  | done : Trace G ∅
  | step {W : Finset V} {s u : V} : Can G W s u → Trace G (W.erase u) → Trace G W

private theorem trace_of_subsets {W : Finset V}
    (h : ∀ U ⊆ W, U.Nonempty → ∃ s u, Can G U s u) : Trace G W := by
  induction n : W.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hw : W.Nonempty
    · obtain ⟨s,u,hu⟩ := h W (Subset.rfl) hw
      apply Trace.step hu
      apply ih (W.erase u).card (by
        rw [← n]
        exact card_lt_card (erase_ssubset hu.2.1)) (W := W.erase u) _ rfl
      intro U hU hN
      exact h U (hU.trans (erase_subset _ _)) hN
    · rw [not_nonempty_iff_eq_empty.mp hw]
      exact Trace.done

def Indep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

def Single (G : SimpleGraph V) (I : Finset V) (s u : V) : Prop :=
  s ∉ I ∧ u ∈ I ∧ G.Adj s u ∧ ∀ v ∈ I, G.Adj s v → v = u

def Link (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj u v := u ∈ I ∧ v ∈ I ∧ u ≠ v ∧
    ∃ s, s ∉ I ∧ G.Adj s u ∧ G.Adj s v ∧ ∀ w ∈ I, G.Adj s w → w = u ∨ w = v
  symm := ⟨fun _ _ h => by
    obtain ⟨hu,hv,hn,s,hs,hsu,hsv,hh⟩ := h
    exact ⟨hv,hu,hn.symm,s,hs,hsv,hsu,fun w hw hea => (hh w hw hea).symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

private theorem nbr_single_or_link {I : Finset V}
    (hind : Indep G I)
    (htwo : ∀ s a b c, a ∈ I → b ∈ I → c ∈ I →
      G.Adj s a → G.Adj s b → G.Adj s c → a ≠ b → a ≠ c → b ≠ c → False)
    {u s : V} (hu : u ∈ I) (hsu : G.Adj s u) :
    Single G I s u ∨ ∃ v, (Link G I).Adj u v ∧ G.Adj s v ∧
      ∀ w ∈ I, G.Adj s w → w = u ∨ w = v := by
  classical
  have hs : s ∉ I := fun hs => hind s hs u hu hsu
  by_cases hh : ∃ v ∈ I, G.Adj s v ∧ v ≠ u
  · obtain ⟨v,hv,hsv,hne⟩ := hh
    have H : ∀ w ∈ I, G.Adj s w → w = u ∨ w = v := by
      intro w hw hsw
      by_contra hb
      push Not at hb
      exact htwo s u v w hu hv hw hsu hsv hsw hne.symm hb.1.symm hb.2.symm
    exact Or.inr ⟨v,⟨hu,hv,hne.symm,s,hs,hsu,hsv,H⟩,hsv,H⟩
  · exact Or.inl ⟨hs,hu,hsu,fun v hv hsv => by
      by_contra hvu
      exact hh ⟨v,hv,hsv,hvu⟩⟩

omit [DecidableEq V] in
private theorem reach_closed {H : SimpleGraph V} {P : V → Prop}
    (h : ∀ {u v}, H.Adj u v → P u → P v)
    {u v : V} (r : H.Reachable u v) (hu : P u) : P v := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact hu
  | cons e _ ih => exact ih (h e hu)


theorem swap_seed [Fintype V] {I : Finset V}
    (hind : Indep G I)
    (hiso : ∀ u ∈ I, ∃ s, G.Adj s u)
    (htwo : ∀ s a b c, a ∈ I → b ∈ I → c ∈ I →
      G.Adj s a → G.Adj s b → G.Adj s c → a ≠ b → a ≠ c → b ≠ c → False) :
    ∃ B : Finset V, B.card = (Finset.univ \ I).card ∧
      Trace G (Finset.univ \ B) := by
  classical
  let L := Link G I
  let C := L.ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  let K (v : V) : C := L.connectedComponentMk v
  let Bad (c : C) : Prop := (∃ u ∈ I, K u = c) ∧
    ¬ ∃ s u, Single G I s u ∧ K u = c
  let A := (Finset.univ : Finset C).filter Bad
  have bad (c : A) : Bad c := (Finset.mem_filter.mp c.property).2
  have witnesses (c : A) : ∃ u v s, K u = c ∧ (L.Adj u v) ∧
      s ∉ I ∧ G.Adj s u ∧ G.Adj s v ∧
      ∀ w ∈ I, G.Adj s w → w = u ∨ w = v := by
    obtain ⟨u,hu,huc⟩ := (bad c).1
    obtain ⟨s,hsu⟩ := hiso u hu
    rcases nbr_single_or_link hind htwo hu hsu with hs|⟨v,hv,hsv,hn⟩
    · exact False.elim ((bad c).2 ⟨s,u,hs,huc⟩)
    · exact ⟨u,v,s,huc,hv,fun hs => hind s hs u hu hsu,hsu,hsv,hn⟩
  choose u v s h using witnesses
  have uI (c : A) : u c ∈ I := (h c).2.1.1
  have sI (c : A) : s c ∉ I := (h c).2.2.1
  have hscomp (c : A) (w : V) (hw : w ∈ I) (he : G.Adj (s c) w) : K w = c := by
    rcases (h c).2.2.2.2.2 w hw he with e|e
    · simpa only [e] using (h c).1
    · have hK : K (u c) = K (v c) := ConnectedComponent.sound ((h c).2.1.reachable)
      rw [e, ← hK, (h c).1]
  have uinj : Function.Injective u := by
    intro a b e
    apply Subtype.ext
    rw [← (h a).1, ← (h b).1, e]
  have sinj : Function.Injective s := by
    intro a b e
    apply Subtype.ext
    have H := hscomp b (u a) (uI a) (e ▸ (h a).2.2.2.1)
    exact (h a).1.symm.trans H
  let US := (Finset.univ : Finset A).image u
  let SS := (Finset.univ : Finset A).image s
  let S : Finset V := Finset.univ \ I
  let B := (S \ SS) ∪ US
  have hU : US ⊆ I := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact uI a
  have hS : SS ⊆ S := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact mem_sdiff.mpr ⟨mem_univ _,sI a⟩
  have hd : Disjoint (S \ SS) US := by
    rw [Finset.disjoint_left]
    exact fun w hw hwu => (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (hU hwu)
  have hc : B.card = S.card := by
    have eq : SS.card = US.card := by
      exact (card_image_of_injective _ sinj).trans (card_image_of_injective _ uinj).symm
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hS, ← eq]
    exact Nat.sub_add_cancel (Finset.card_le_card hS)
  refine ⟨B,hc,trace_of_subsets ?_⟩
  intro W hWB hW
  have hWB' {w : V} (hw : w ∈ W) : w ∉ B := (mem_sdiff.mp (hWB hw)).2
  have uBlue (c : A) : u c ∉ W :=
    fun hu => hWB' hu (mem_union_right _ (mem_image_of_mem u (mem_univ c)))
  have outBlue {w : V} (hw : w ∉ I) (hws : w ∉ SS) : w ∉ W :=
    fun h => hWB' h (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hw⟩,hws⟩))
  by_contra stuck
  have sBlue (c : A) : s c ∉ W := by
    intro hs
    apply stuck
    refine ⟨u c,s c,uBlue c,hs,(h c).2.2.2.1.symm,?_⟩
    intro w hw he
    have hwi : w ∉ I := fun hi => hind (u c) (uI c) w hi he
    have hws : w ∈ SS := by
      by_contra hn
      exact outBlue hwi hn hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hws
    have e : c = a := Subtype.ext ((h c).1.symm.trans (hscomp a (u c) (uI c) he.symm))
    exact congrArg s e.symm
  have allsBlue {w : V} (hw : w ∉ I) : w ∉ W := by
    by_cases h : w ∈ SS
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact sBlue a
    · exact outBlue hw h
  have LC {a b : V} (e : L.Adj a b) (ha : a ∉ W) : b ∉ W := by
    intro hb
    obtain ⟨_,_,_,x,hxi,hxa,hxb,hx⟩ := e
    apply stuck
    refine ⟨x,b,allsBlue hxi,hb,hxb,?_⟩
    intro v hv hev
    rcases hx v (by_contra fun h => allsBlue h hv) hev with rfl|rfl
    · exact False.elim (ha hv)
    · rfl
  obtain ⟨w,hw⟩ := hW
  have wi : w ∈ I := by_contra fun h => allsBlue h hw
  have bw : ¬ Bad (K w) := by
    intro hbw
    let a : A := ⟨K w, Finset.mem_filter.mpr ⟨mem_univ _,hbw⟩⟩
    have e : K (u a) = K w := (h a).1
    exact (reach_closed LC (ConnectedComponent.exact e) (uBlue a)) hw
  have hsingle : ∃ x a, Single G I x a ∧ K a = K w := by
    by_contra h
    exact bw ⟨⟨w,wi,rfl⟩,h⟩
  obtain ⟨x,a,ha,e⟩ := hsingle
  have haBlue : a ∉ W := by
    intro hau
    apply stuck
    exact ⟨x,a,allsBlue ha.1,hau,ha.2.2.1,
      fun v hv he => ha.2.2.2 v (by_contra fun hh => allsBlue hh hv) he⟩
  exact (reach_closed LC (ConnectedComponent.exact e) haBlue) hw

def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ s a b c, G.Adj s a → G.Adj s b → G.Adj s c →
    a ≠ b → a ≠ c → b ≠ c → ¬G.Adj a b → ¬G.Adj a c → ¬G.Adj b c → False

/-- For every vertex cover S, find a zero-forcing set of exactly its size. -/
theorem clawfree_cover [Fintype V] (hf : ClawFree G)
    (hiso : ∀ u, ∃ s, G.Adj s u) (S : Finset V)
    (cover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    ∃ B : Finset V, B.card = S.card ∧ Trace G (Finset.univ \ B) := by
  let I := Finset.univ \ S
  have hi {u : V} (h : u ∈ I) : u ∉ S := (mem_sdiff.mp h).2
  have hind : Indep G I := fun u hu v hv e => (cover u v e).elim (hi hu) (hi hv)
  obtain ⟨B,hB,hT⟩ := swap_seed hind (fun u _ => hiso u) (fun s a b c ha hb hc
    hsa hsb hsc hab hac hbc => hf s a b c hsa hsb hsc hab hac hbc
      (hind a ha b hb) (hind a ha c hc) (hind b hb c hc))
  have he : (Finset.univ \ I : Finset V) = S := by
    ext x
    simp [I]
  exact ⟨B,hB.trans (congrArg Finset.card he),hT⟩


/-- The unmodified cover forces precisely when every auxiliary component
on the independent side has a singleton support. No assumption on isolates
is needed for this characterization. -/
theorem cover_forces_iff {I : Finset V} (hind : Indep G I)
    (htwo : ∀ s a b c, a ∈ I → b ∈ I → c ∈ I →
      G.Adj s a → G.Adj s b → G.Adj s c → a ≠ b → a ≠ c → b ≠ c → False) :
    Trace G I ↔ ∀ u ∈ I, ∃ s v, Single G I s v ∧ (Link G I).Reachable v u := by
  classical
  constructor
  · intro h u hu
    by_contra hb
    let P (v : V) := v ∈ I ∧ (Link G I).Reachable v u
    have huP : P u := ⟨hu,SimpleGraph.Reachable.rfl⟩
    have blocked {W : Finset V} (hW : Trace G W) (sub : W ⊆ I)
        (full : ∀ v, P v → v ∈ W) : False := by
      induction hW with
      | done => exact notMem_empty _ (full u huP)
      | @step W s w e rest ih =>
        apply ih ((erase_subset _ _).trans sub)
        intro v hv
        apply mem_erase.mpr
        refine ⟨?_,full v hv⟩
        intro he
        subst v
        rcases nbr_single_or_link hind htwo hv.1 e.2.2.1 with hsingle|⟨b,hb',hsb,_⟩
        · exact hb ⟨s,w,hsingle,hv.2⟩
        · have hbP : P b := ⟨hb'.2.1,hb'.reachable.symm.trans hv.2⟩
          exact hb'.2.2.1 (e.2.2.2 b (full b hbP) hsb).symm
    exact blocked h Subset.rfl (fun _ h => h.1)
  · intro rooted
    apply trace_of_subsets
    intro W hWI hW
    by_contra stuck
    have link_closed {a b : V} (e : (Link G I).Adj a b) (ha : a ∉ W) : b ∉ W := by
      intro hb
      obtain ⟨_,_,_,x,hxi,hxa,hxb,hx⟩ := e
      apply stuck
      refine ⟨x,b,fun h => hxi (hWI h),hb,hxb,?_⟩
      intro v hv hev
      rcases hx v (hWI hv) hev with rfl|rfl
      · exact False.elim (ha hv)
      · rfl
    obtain ⟨u,hu⟩ := hW
    obtain ⟨s,v,hsv,r⟩ := rooted u (hWI hu)
    have hv : v ∉ W := by
      intro hv
      apply stuck
      exact ⟨s,v,fun h => hsv.1 (hWI h),hv,hsv.2.2.1,
        fun w hw he => hsv.2.2.2 w (hWI hw) he⟩
    exact reach_closed link_closed r hv hu

#print axioms swap_seed
#print axioms clawfree_cover
#print axioms cover_forces_iff
end CoverForcing
