import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! During PSD forcing the boundary of each white component is at most
the original seed size. The source of a force leaves the boundary of
each child component, paying for the new colored vertex. -/
namespace PSDBoundary
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def White (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj a b := a∈U ∧ b∈U ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.2.2⟩

omit [DecidableEq V] in
private theorem white_mono {U W : Finset V} (h : U⊆W) : White G U≤White G W :=
  fun _ _ e=>⟨h e.1,h e.2.1,e.2.2⟩

def Can (G : SimpleGraph V) (U : Finset V) (s u : V) : Prop :=
  s∉U ∧ u∈U ∧ G.Adj s u ∧
  ∀ v∈U,(White G U).Reachable u v → G.Adj s v → v=u

inductive Trace (G : SimpleGraph V) : Finset V → Prop
  | done : Trace G ∅
  | step {U : Finset V} {s u : V} : Can G U s u → Trace G (U.erase u) → Trace G U

noncomputable def boundary [Fintype V] (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V := by
  classical
  exact univ.filter (fun x => x∉U ∧ ∃ w∈U,(White G U).Reachable v w ∧ G.Adj x w)

theorem mem_boundary [Fintype V] {U : Finset V} {v x : V} :
    x∈boundary G U v ↔ x∉U ∧ ∃ w∈U,(White G U).Reachable v w ∧ G.Adj x w := by
  classical
  simp [boundary]

private theorem boundary_initial [Fintype V] (S : Finset V) (v : V) :
    (boundary G (univ \ S) v).card≤S.card := by
  apply card_le_card
  intro x hx
  by_contra xN
  exact (mem_boundary.mp hx).1 (mem_sdiff.mpr ⟨mem_univ _,xN⟩)

theorem component_bound_step [Fintype V] {U : Finset V} {s u v : V}
    (h : Can G U s u) :
    (boundary G (U.erase u) v).card ≤ (boundary G U v).card := by
  classical
  have B : ∀ {w}, (White G (U.erase u)).Reachable v w → (White G U).Reachable v w :=
    fun r => r.mono (white_mono (erase_subset _ _))
  have fromOld {x : V} (hx : x∈boundary G (U.erase u) v) (hne : x≠u) :
      x∈boundary G U v := by
    obtain ⟨xcb,w,hw,rr,e⟩ := mem_boundary.mp hx
    exact mem_boundary.mpr ⟨fun xu=>xcb (mem_erase.mpr ⟨hne,xu⟩),w,
      mem_of_mem_erase hw,B rr,e⟩
  by_cases r : (White G U).Reachable v u
  · have sOld : s∈boundary G U v := mem_boundary.mpr ⟨h.1,u,h.2.1,r,h.2.2.1⟩
    have sNew : s∉boundary G (U.erase u) v := by
      intro P
      obtain ⟨_,w,hw,q,he⟩ := mem_boundary.mp P
      exact (ne_of_mem_erase hw) (h.2.2.2 w (mem_of_mem_erase hw) (r.symm.trans (B q)) he)
    have sub : boundary G (U.erase u) v ⊆ insert u ((boundary G U v).erase s) := by
      intro x hx
      by_cases eq : x=u
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e=>sNew (e ▸ hx),fromOld hx eq⟩)
    have un : u∉(boundary G U v).erase s :=
      fun x=>(mem_boundary.mp (mem_of_mem_erase x)).1 h.2.1
    have cb := card_le_card sub
    rw [card_insert_of_notMem un,card_erase_of_mem sOld] at cb
    have n := card_pos.mpr ⟨s,sOld⟩
    omega
  · apply card_le_card
    intro x hx
    apply fromOld hx
    intro e
    subst x
    obtain ⟨_,w,hw,q,he⟩ := mem_boundary.mp hx
    have ww : (White G U).Adj w u := ⟨mem_of_mem_erase hw,h.2.1,he.symm⟩
    exact r ((B q).trans ww.reachable)

private theorem boundary_singleton [Fintype V] [DecidableRel G.Adj] (u : V) :
    boundary G {u} u = G.neighborFinset u := by
  ext x
  rw [mem_boundary,G.mem_neighborFinset]
  constructor
  · rintro ⟨_,w,hw,_,e⟩
    have he : w=u := mem_singleton.mp hw
    exact he ▸ e.symm
  · intro e
    exact ⟨fun hx=>e.ne (mem_singleton.mp hx).symm,u,mem_singleton_self _,Reachable.rfl,e.symm⟩

theorem some_small_degree [Fintype V] [DecidableRel G.Adj] {U : Finset V}
    (h : Trace G U) (hne : U.Nonempty) (z : ℕ)
    (bound : ∀ v∈U,(boundary G U v).card≤z) : ∃ v, G.degree v≤z := by
  induction h with
  | done =>
    obtain ⟨v,hv⟩ := hne
    exact (notMem_empty v hv).elim
  | @step U s u e _ ih =>
    by_cases rem : (U.erase u).Nonempty
    · exact ih rem (fun v hv=> (component_bound_step (v:=v) e).trans (bound v (mem_of_mem_erase hv)))
    · have eq : U={u} := by
        ext v
        constructor
        · intro hv
          by_cases h : v=u
          · exact mem_singleton.mpr h
          · exact (rem ⟨v,mem_erase.mpr ⟨h,hv⟩⟩).elim
        · intro hv
          exact (mem_singleton.mp hv).symm ▸ e.2.1
      have B := bound u e.2.1
      rw [eq,boundary_singleton,card_neighborFinset_eq_degree] at B
      exact ⟨u,B⟩

/-- The minimum degree is bounded by the size of every PSD forcing set. -/
theorem degree_le_psd [Fintype V] [Nonempty V] [DecidableRel G.Adj] {S : Finset V}
    (h : Trace G (univ \ S)) : ∃ v, G.degree v≤S.card := by
  by_cases hne : (univ \ S).Nonempty
  · exact some_small_degree h hne S.card (fun v _=>boundary_initial S v)
  · have e : S=univ := by
      ext v
      simp only [mem_univ,iff_true]
      by_contra hn
      exact hne ⟨v,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨v,?_⟩
    rw [e,← card_neighborFinset_eq_degree]
    exact card_le_card (subset_univ _)

theorem normalized_1152 [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : ∀ v,G.degree v=d) {S : Finset V}
    (h : Trace G (univ \ S)) : d≤S.card := by
  obtain ⟨v,hv⟩ := degree_le_psd h
  exact hreg v ▸ hv

#print axioms component_bound_step
#print axioms normalized_1152
end PSDBoundary
