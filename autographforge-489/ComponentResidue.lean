import Proof102
import SlaterResidue

/-! The harmonic degree potential pays at least one per connected component;
a chordal cograph has independent domination equal to its component count. -/
namespace ComponentResidue
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem score_ge_components :
    (Nat.card G.ConnectedComponent : ℚ) ≤ SlaterResidue.score (SlaterResidue.degrees G) := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let C := G.ConnectedComponent
  let F (c : C) := (univ : Finset V).filter fun x => G.connectedComponentMk x=c
  let w (v : V) : ℚ := 1/((G.degree v:ℚ)+1)
  have he : SlaterResidue.score (SlaterResidue.degrees G) = ∑ v,w v := by
    unfold SlaterResidue.score SlaterResidue.degrees
    rw [Multiset.map_map]
    rfl
  have split : (∑ c : C, ∑ v∈F c, w v) = ∑ v, w v :=
    sum_fiberwise_of_maps_to (s:=univ) (t:=(univ : Finset C)) (g:=G.connectedComponentMk)
      (fun _ _ => mem_univ _) w
  have fiber_bound (c : C) : (1:ℚ) ≤ ∑ v∈F c,w v := by
    obtain ⟨v,hv⟩ : ∃ v, G.connectedComponentMk v=c := by
      exact Quot.exists_rep c
    have mem : v∈F c := mem_filter.mpr ⟨mem_univ _,hv⟩
    have posN : 0 < (F c).card := card_pos.mpr ⟨v,mem⟩
    have pos : (0:ℚ)<((F c).card:ℚ) := by exact_mod_cast posN
    have hpoint (x : V) (hx : x∈F c) : (1:ℚ)/((F c).card:ℚ) ≤ w x := by
      have sub : G.neighborFinset x ⊆ (F c).erase x := by
        intro y hy
        have ad := (G.mem_neighborFinset _ _).mp hy
        have hc : G.connectedComponentMk y=c :=
          (ConnectedComponent.connectedComponentMk_eq_of_adj ad.symm).trans (mem_filter.mp hx).2
        exact mem_erase.mpr ⟨ad.ne.symm,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
      have h := card_le_card sub
      rw [card_erase_of_mem hx] at h
      have low : (G.degree x:ℚ)+1≤((F c).card:ℚ) := by
        have pb : G.degree x+1≤(F c).card := by change G.degree x≤(F c).card-1 at h; omega
        exact_mod_cast pb
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) low
    calc (1:ℚ) = ∑ _v∈F c, (1:ℚ)/((F c).card:ℚ) := by
          simp only [sum_const,nsmul_eq_mul]
          field_simp
      _ ≤ _ := sum_le_sum hpoint
  rw [he,← split,Nat.card_eq_fintype_card]
  calc (Fintype.card C:ℚ) = ∑ _c : C, 1 := by simp
    _ ≤ _ := sum_le_sum fun c _ => fiber_bound c

omit [DecidableEq V] in
theorem residue_ge_components {r : ℕ}
    (h : SlaterResidue.CompleteReduction (SlaterResidue.degrees G) r) :
    Nat.card G.ConnectedComponent≤r := by
  exact_mod_cast (score_ge_components G).trans (SlaterResidue.residue_ge_score h)

theorem normalized_489 {r : ℕ} (hc : CographIndependent.Cograph G)
    (hh : CographIndependent.Chordal G)
    (ht : SlaterResidue.CompleteReduction (SlaterResidue.degrees G) r) :
    CographIndependent.independentDomination G≤r := by
  have eq := (CographIndependent.chordal_cograph_domination_eq_independent_domination hc hh).2
  rw [eq]
  exact residue_ge_components G ht

#print axioms residue_ge_components
#print axioms normalized_489
end ComponentResidue
