import CardinalityCutLowerWitnessGeneric

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Add a maximal missing member to a lower slice. Its score contribution
may replace the entire upper slice: if it never exceeds that upper
credit on the uncut ground set, a lower witness transfers to the
original family. -/
theorem cardinalityWeighted_cut_add_missing
    (F : Finset (Finset V)) (U : Finset V) (z : V)
    (hcut : (U.erase z)∈F) (non : (U.erase z).Nonempty)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (B : Finset V) (bsub : B⊆U.erase z) (bmiss : B∉F)
    (maximal : ∀ A : Finset V, B⊆A → A⊆U.erase z → A≠B → A∈F)
    (credit : ∀ x∈U.erase z,
      contribution x B ≤ score (F.filter (fun A => z∈A)) x)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤(U.erase z).card →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  let W := U.erase z
  let L := F.filter (fun A => z∉A)
  let H := F.filter (fun A => z∈A)
  let G := insert B L
  have lower (A : Finset V) (al : A∈L) : A⊆W := by
    obtain ⟨aF,az⟩ := mem_filter.mp al
    exact fun x xa => mem_erase.mpr ⟨fun e => az (e ▸ xa),hsub A aF xa⟩
  have each (A : Finset V) (aG : A∈G) : A⊆W := by
    rcases mem_insert.mp aG with rfl|q
    · exact bsub
    · exact lower A q
  have inc : W∈L := mem_filter.mpr ⟨hcut,notMem_erase _ _⟩
  have incG : W∈G := mem_insert_of_mem inc
  have addB (A : Finset V) (aG : A∈G) : A∪B∈G := by
    by_cases e : A∪B=B
    · exact mem_insert.mpr (Or.inl e)
    have su : A∪B⊆W := union_subset (each A aG) bsub
    have yes := maximal (A∪B) subset_union_right su e
    have nz : z∉A∪B := fun q => (notMem_erase _ _) (su q)
    exact mem_insert_of_mem (mem_filter.mpr ⟨yes,nz⟩)
  have joined (A : Finset V) (aG : A∈G) (C : Finset V) (cG : C∈G) :
      A∪C∈G := by
    rcases mem_insert.mp aG with rfl|aL
    · rw [union_comm]
      exact addB C cG
    rcases mem_insert.mp cG with rfl|cL
    · exact addB A aG
    obtain ⟨aF,az⟩ := mem_filter.mp aL
    obtain ⟨cF,cz⟩ := mem_filter.mp cL
    exact mem_insert_of_mem (mem_filter.mpr ⟨hu A aF C cF,fun p => (mem_union.mp p).elim az cz⟩)
  have cap : (G.biUnion id).card≤W.card := card_le_card (biUnion_subset.mpr each)
  obtain ⟨x,xG⟩ := small G ⟨W,incG,non⟩ joined cap
  have xW : x∈W := by
    by_contra xout
    have away : ∀ A∈G,x∉A := fun A aG xa => xout (each A aG xa)
    have no : G.filter (fun A => x∈A)=∅ :=
      eq_empty_iff_forall_notMem.mpr (fun A a => away A (mem_filter.mp a).1 (mem_filter.mp a).2)
    rw [filter_eq_self.mpr away,no,sum_empty] at xG
    have y : 0<∑ A∈G,(A.card+1) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨W,incG,by omega⟩
    omega
  have added : B∉L := fun b => bmiss (mem_filter.mp b).1
  have xL : score G x = contribution x B + score L x := by
    unfold score
    exact sum_insert added
  have combined : score L x+score H x=score F x := by
    simpa only [L,H,score,not_not] using
      (sum_filter_add_sum_filter_not F (fun A => z∉A) (contribution x))
  have low : 0≤score G x := (score_nonneg_iff G x).mpr xG
  have gain : contribution x B≤score H x := credit x xW
  exact ⟨x,(score_nonneg_iff F x).mp (by omega)⟩

/-- The nine-set immediately below a present ten-set is automatically
maximal missing if absent. A mild cut deficit then has an explicit
certificate using the same ten-point theorem. -/
theorem cardinalityWeighted_cut_add_missing_coatom
    (F : Finset (Finset V)) (U : Finset V) (z y : V)
    (hcut : (U.erase z)∈F) (yu : y∈U.erase z) (size : (U.erase z).card=10)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (missing : ((U.erase z).erase y)∉F)
    (marked : (-10:ℤ)≤score (F.filter (fun A => z∈A)) y)
    (other : ∀ x∈(U.erase z).erase y,
      (9:ℤ)≤score (F.filter (fun A => z∈A)) x)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  let W := U.erase z
  let B := W.erase y
  have Wsz : W.card=10 := size
  have b9 : B.card=9 := by rw [show B.card=W.card-1 from card_erase_of_mem yu,Wsz]
  have atTop : ∀ A : Finset V, B⊆A → A⊆W → A≠B → A∈F := by
    intro A ba aw ne
    have lt : B.card<A.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ba,Ne.symm ne⟩)
    have cap : A.card≤W.card := card_le_card aw
    have sz : A.card=W.card := by omega
    exact (eq_of_subset_of_card_le aw sz.ge).symm ▸ hcut
  refine cardinalityWeighted_cut_add_missing F U z hcut ⟨y,yu⟩ hsub hu
    B (erase_subset _ _) missing atTop ?_ ?_
  · intro x xW
    by_cases xy : x=y
    · subst x
      have yB : y∉B := notMem_erase _ _
      simpa [contribution,yB,b9] using marked
    · have xB : x∈B := mem_erase.mpr ⟨xy,xW⟩
      simpa [contribution,xB,b9] using other x xB
  · simpa [size] using small

/-- Conversely, a minimal nonempty member can be removed from the
lower slice. The signed score of this removal may replace the upper
slice, extending the safe-cut rule when not all upper scores are ≥0. -/
theorem cardinalityWeighted_cut_remove_minimal
    (F : Finset (Finset V)) (U : Finset V) (z : V)
    (hcut : (U.erase z)∈F) (non : (U.erase z).Nonempty)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (B : Finset V) (bF : B∈F) (bz : z∉B) (bne : B.Nonempty)
    (keep : U.erase z≠B)
    (minimal : ∀ A∈F,z∉A → A⊆B → A.Nonempty → A=B)
    (credit : ∀ x∈U.erase z,
      -contribution x B ≤ score (F.filter (fun A => z∈A)) x)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤(U.erase z).card →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  let W := U.erase z
  let L := F.filter (fun A => z∉A)
  let H := F.filter (fun A => z∈A)
  let G := L.erase B
  have bL : B∈L := mem_filter.mpr ⟨bF,bz⟩
  have incG : W∈G := mem_erase.mpr ⟨keep,mem_filter.mpr ⟨hcut,notMem_erase _ _⟩⟩
  have each (A : Finset V) (aG : A∈G) : A⊆W := by
    obtain ⟨aF,az⟩ := mem_filter.mp (mem_erase.mp aG).2
    exact fun x xa => mem_erase.mpr ⟨fun e => az (e ▸ xa),hsub A aF xa⟩
  have joined (A : Finset V) (aG : A∈G) (C : Finset V) (cG : C∈G) :
      A∪C∈G := by
    obtain ⟨an,al⟩ := mem_erase.mp aG
    obtain ⟨cn,cl⟩ := mem_erase.mp cG
    obtain ⟨aF,az⟩ := mem_filter.mp al
    obtain ⟨cF,cz⟩ := mem_filter.mp cl
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hu _ aF _ cF,fun q => (mem_union.mp q).elim az cz⟩⟩
    intro e
    have emptyA : A=∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro aN
      exact an (minimal _ aF az (e ▸ subset_union_left) aN)
    have emptyC : C=∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro cN
      exact cn (minimal _ cF cz (e ▸ subset_union_right) cN)
    have zero : B=∅ := by simpa [emptyA,emptyC] using e.symm
    exact (not_nonempty_iff_eq_empty.mpr zero) bne
  have cap : (G.biUnion id).card≤W.card := card_le_card (biUnion_subset.mpr each)
  obtain ⟨x,xG⟩ := small G ⟨W,incG,non⟩ joined cap
  have xW : x∈W := by
    by_contra xout
    have away : ∀ A∈G,x∉A := fun A aG xa => xout (each A aG xa)
    have no : G.filter (fun A => x∈A)=∅ :=
      eq_empty_iff_forall_notMem.mpr (fun A a => away A (mem_filter.mp a).1 (mem_filter.mp a).2)
    rw [filter_eq_self.mpr away,no,sum_empty] at xG
    have y : 0<∑ A∈G,(A.card+1) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨W,incG,by omega⟩
    omega
  have part : score G x + contribution x B=score L x := by
    unfold score
    exact sum_erase_add _ _ bL
  have combined : score L x+score H x=score F x := by
    simpa only [L,H,score,not_not] using
      (sum_filter_add_sum_filter_not F (fun A => z∉A) (contribution x))
  have low : 0≤score G x := (score_nonneg_iff G x).mpr xG
  have gain : -contribution x B≤score H x := credit x xW
  exact ⟨x,(score_nonneg_iff F x).mp (by omega)⟩

#print axioms cardinalityWeighted_cut_remove_minimal
#print axioms cardinalityWeighted_cut_add_missing
#print axioms cardinalityWeighted_cut_add_missing_coatom
end UnionClosedBoundary
