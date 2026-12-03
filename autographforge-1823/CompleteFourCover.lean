import PathMatchingCover

namespace CompleteFourCover
open Finset SimpleGraph ClawFreeTree
open scoped Sym2

abbrev V := Fin 4

def G : SimpleGraph V := ⊤
instance : DecidableRel G.Adj := fun x y=>decidable_of_iff (x≠y) Iff.rfl

private theorem connected : G.Connected := by
  refine ⟨fun x y=>?_⟩
  by_cases e : x=y
  · subst y
    exact Reachable.rfl
  · exact (show G.Adj x y from e).reachable

private theorem cubic : ∀ v : V,G.degree v=3 := by
  intro v
  have h : G.IsUniversal v := fun u ne=>show G.Adj v u from ne
  simpa using (G.degree_eq_card_sub_one v).mpr h

private theorem claw_free : ClawFree G := by
  intro c a b d ca cb cd ab ad bd
  exact Or.inl (show G.Adj a b from ab)

private instance (C : Finset V) : Decidable (Covers G C) := by unfold Covers; infer_instance
private instance (M : MatchingTotal.Family V) : Decidable (MatchingTotal.Matching M) := by
  unfold MatchingTotal.Matching
  infer_instance

private theorem covers_small_check : ∀ C∈(univ : Finset V).powerset,Covers G C → 3≤C.card := by
  decide +kernel

private theorem cover_exact : coverNumber G=3 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0,1,2},by decide +kernel,by decide +kernel⟩
  · let S : Set ℕ := {m | ∃ C : Finset V,Covers G C ∧ C.card=m}
    have non : S.Nonempty := ⟨3,{0,1,2},by decide +kernel,by decide +kernel⟩
    obtain ⟨C,hC,eq⟩ := Nat.sInf_mem non
    change 3≤sInf S
    rw [←eq]
    exact covers_small_check C (mem_powerset.mpr (subset_univ _)) hC

private theorem has_edge {a b : V} (h : a≠b) : ({a,b}:Finset V)∈MatchingTotal.edges G :=
  mem_image.mpr ⟨s(a,b),G.mem_edgeFinset.mpr (show G.Adj a b from h),Sym2.toFinset_mk_eq⟩

private theorem match_small {M : MatchingTotal.Family V}
    (sub : M⊆MatchingTotal.edges G) (h : MatchingTotal.Matching M) : M.card≤2 := by
  have size (e : Finset V) (em : e∈M) : e.card=2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (sub em)
    induction p using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.toFinset_mk_eq]
      have a : G.Adj x y := G.mem_edgeFinset.mp hp
      exact card_pair a.ne
  have pd : (M : Set (Finset V)).PairwiseDisjoint id := fun p hp q hq ne=>h p hp q hq ne
  have le : (M.biUnion id).card≤4 := by simpa using card_le_univ (M.biUnion id)
  rw [card_biUnion pd] at le
  simp only [id_eq] at le
  rw [sum_congr rfl size, sum_const, Nat.nsmul_eq_mul] at le
  omega

private theorem matching_exact : matchingNumber G=2 := by
  let S : Set ℕ := {m | ∃ M : MatchingTotal.Family V,
    M⊆MatchingTotal.edges G ∧ MatchingTotal.Matching M ∧ M.card=m}
  have two : (2:ℕ)∈S := by
    refine ⟨{{0,1},{2,3}},?_,by decide +kernel,by decide +kernel⟩
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact has_edge (by decide)
    · rw [mem_singleton.mp he]
      exact has_edge (by decide)
  have bound : ∀ m∈S,m≤2 := by
    rintro m ⟨M,sub,ok,rfl⟩
    exact match_small sub ok
  exact le_antisymm (csSup_le ⟨2,two⟩ bound) (le_csSup ⟨2,bound⟩ two)

theorem normalized1823_false : G.Connected ∧ ClawFree G ∧ (∀ v : V,G.degree v=3) ∧
    coverNumber G=3 ∧ matchingNumber G=2 ∧ ¬3*coverNumber G≤4*matchingNumber G := by
  refine ⟨connected,claw_free,cubic,cover_exact,matching_exact,?_⟩
  rw [cover_exact,matching_exact]
  decide +kernel

#print axioms normalized1823_false
end CompleteFourCover
