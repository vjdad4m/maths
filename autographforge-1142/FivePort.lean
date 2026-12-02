import CubicLocalCut

/-! Any five-vertex cubic region with just three exits is K₂,₃;
the exits are one each at the three degree-two vertices. -/
namespace CubicLocalCut
open Finset SimpleGraph
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem five_is_complete_two_three (cub : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {s : Finset V} (sz : s.card=5) (cross : crossing G s=3) :
    ∃ a∈s,∃ b∈s,a≠b ∧
      (∀ x∈s,∀ y∈s,G.Adj x y ↔
        ((x=a ∨ x=b) ∧ y≠a ∧ y≠b) ∨ ((y=a ∨ y=b) ∧ x≠a ∧ x≠b)) ∧
      (∀ x∈s,(boundary G s x).card=if x=a ∨ x=b then 0 else 1) := by
  classical
  let Port := s.filter (fun x=>0<(boundary G s x).card)
  have ps : Port⊆s := filter_subset _ _
  have B : Port.card≤3 := by
    have low : (∑ _x∈Port,1 : ℕ)≤∑ x∈Port,(boundary G s x).card :=
      sum_le_sum (fun x hx=>(mem_filter.mp hx).2)
    have high := sum_le_sum_of_subset (f:=fun x=>(boundary G s x).card) ps
    change (∑ x∈Port,(boundary G s x).card)≤crossing G s at high
    rw [sum_const,smul_eq_mul,mul_one] at low
    omega
  have two : 2≤(s\Port).card := by
    have T := card_sdiff_add_card_eq_card ps
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<(s\Port).card by omega)
  obtain ⟨as,ap⟩ := mem_sdiff.mp ha
  obtain ⟨bs,bp⟩ := mem_sdiff.mp hb
  have za : (boundary G s a).card=0 := by
    by_contra x
    exact ap (mem_filter.mpr ⟨as,by omega⟩)
  have zb : (boundary G s b).card=0 := by
    by_contra x
    exact bp (mem_filter.mpr ⟨bs,by omega⟩)
  let N (x : V) := (G.neighborFinset x)∩s
  have budget (x : V) : (boundary G s x).card+(N x).card=3 := by
    have T := card_sdiff_add_card_inter (G.neighborFinset x) s
    rw [card_neighborFinset_eq_degree,cub] at T
    exact T
  have cA : (N a).card=3 := by have H:=budget a; omega
  have cB : (N b).card=3 := by have H:=budget b; omega
  have ns (x : V) : N x⊆s := inter_subset_right
  have un (x y : V) : y∈N x ↔ G.Adj x y ∧ y∈s := by
    simp [N,mem_neighborFinset]
  have notab : ¬G.Adj a b := by
    intro e
    have D : Disjoint (N a) (N b) := by
      rw [Finset.disjoint_left]
      exact fun _ hx hy=>tri _ _ _ e ((un _ _).mp hx).1 ((un _ _).mp hy).1
    have C := card_le_card (union_subset (ns a) (ns b))
    rw [card_union_of_disjoint D,cA,cB,sz] at C
    omega
  let rest := s\{a,b}
  have cr : rest.card=3 := by
    have P := card_sdiff_add_card_eq_card (show ({a,b}:Finset V)⊆s from by
      intro x hx
      rcases mem_insert.mp hx with e|e
      · simpa only [e] using as
      · rw [mem_singleton] at e
        simpa only [e] using bs)
    change rest.card+({a,b}:Finset V).card=s.card at P
    rw [card_pair ab,sz] at P
    omega
  have belong (x : V) : x∈rest ↔ x∈s ∧ x≠a ∧ x≠b := by simp [rest,not_or]
  have Na : N a=rest := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x h
    obtain ⟨e,ins⟩ := (un a x).mp h
    exact (belong x).mpr ⟨ins,e.ne.symm,fun eq=>notab (eq ▸ e)⟩
  have Nb : N b=rest := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x h
    obtain ⟨e,ins⟩ := (un b x).mp h
    exact (belong x).mpr ⟨ins,fun eq=>notab (eq ▸ e.symm),e.ne.symm⟩
  have aa {x : V} (mem : x∈rest) : G.Adj a x := ((un a x).mp (Na.symm ▸ mem)).1
  have bb {x : V} (mem : x∈rest) : G.Adj b x := ((un b x).mp (Nb.symm ▸ mem)).1
  have apart {x y : V} (hx : x∈rest) (hy : y∈rest) : ¬G.Adj x y := tri a x y (aa hx) (aa hy)
  have desc {x : V} (hx : x∈rest) : N x={a,b} := by
    ext y
    constructor
    · intro h
      obtain ⟨e,ys⟩ := (un x y).mp h
      rw [mem_insert,mem_singleton]
      by_contra! h
      exact apart hx ((belong y).mpr ⟨ys,h.1,h.2⟩) e
    · intro h
      rcases mem_insert.mp h with eq|e
      · subst y
        exact (un x a).mpr ⟨(aa hx).symm,as⟩
      · have eq := mem_singleton.mp e
        subst y
        exact (un x b).mpr ⟨(bb hx).symm,bs⟩
  refine ⟨a,as,b,bs,ab,?_,?_⟩
  · intro x xs y ys
    by_cases c : x=a ∨ x=b
    · rcases c with e|e
      · subst x
        have P := un a y
        rw [Na,belong] at P
        simpa [ys] using P.symm
      · subst x
        have P := un b y
        rw [Nb,belong] at P
        simpa [ys] using P.symm
    · have h := not_or.mp c
      have P := un x y
      rw [desc ((belong x).mpr ⟨xs,h.1,h.2⟩),mem_insert,mem_singleton] at P
      simpa [c,h.1,h.2,ys] using P.symm
  · intro x xs
    split
    · rcases ‹x=a ∨ x=b› with e|e
      · simpa only [e] using za
      · simpa only [e] using zb
    · have h := not_or.mp ‹¬(x=a ∨ x=b)›
      have Q := budget x
      rw [desc ((belong x).mpr ⟨xs,h.1,h.2⟩),card_pair ab] at Q
      omega

#print axioms five_is_complete_two_three
end CubicLocalCut
