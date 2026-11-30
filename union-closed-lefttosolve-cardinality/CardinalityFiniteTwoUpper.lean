import CardinalityFiniteSingleCore

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]

/-- A checked cut: the only codewords that can meet the nonempty core
are the full ground set and one fixed proper set containing the core. -/
def twoUpperCheck (n : ℕ) (s : OmissionShape) (c r : ℕ) : Prop :=
  c<2^n ∧ r<2^n ∧ 0<rank n c ∧ c&&&r=c ∧ r≠full n ∧
  ∀ a ∈ List.range (2^n), allowsShape n s a = true → c&&&a≠0 → a=r ∨ a=full n

instance (n : ℕ) (s : OmissionShape) (c r : ℕ) : Decidable (twoUpperCheck n s c r) := by
  unfold twoUpperCheck
  infer_instance

theorem cardinalityWeighted_two_upper {n : ℕ} {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (htop : U∈F) (hU : U.card=n)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (c r : ℕ) (check : twoUpperCheck n E.shape c r)
    (lower : ∀ G : Finset (Finset V), (∃ A∈G, A.Nonempty) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) → (G.biUnion id).card≤n-rank n c →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  obtain ⟨cl,rl,cp,sup,sr,caseOf⟩ := check
  obtain ⟨C,cU,fc⟩ := E.surj c cl
  obtain ⟨R,rU,fr⟩ := E.surj r rl
  have cc : C.card = rank n c := by
    unfold rank
    rw [← fc,E.rank _ cU]
  have cn : C.Nonempty := card_pos.mp (cc.trans_gt cp)
  have cR : C ⊆ R := by
    intro x xC
    have xU := cU xC
    obtain ⟨i,ix⟩ := finite_mask_slot_of_point E x xU
    have b := (mem_point_iff_bit E x xU i ix C cU).mp xC
    rw [fc] at b
    have e := congrArg (fun z : ℕ => z.testBit i.val) sup
    rw [Nat.testBit_and,b,Bool.true_and] at e
    exact (mem_point_iff_bit E x xU i ix R rU).mpr (fr ▸ e)
  have top : E.f U = full n := by
    have e : decode n (E.f U) = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin,E.rank _ Subset.rfl,hU])
    have h := code_decode n (E.f U) (E.bound _)
    rw [e,full_is_code] at h
    exact h.symm
  have Rne : R ≠ U := fun e => sr (fr.symm.trans (e ▸ top))
  have rlt : R.card < U.card := card_lt_card (ssubset_of_subset_of_ne rU Rne)
  have dich (A : Finset V) (aF : A∈F) (hit : ¬Disjoint C A) : A=R ∨ A=U := by
    obtain ⟨x,xC,xA⟩ := Finset.not_disjoint_iff.mp hit
    have xU := cU xC
    obtain ⟨i,ix⟩ := finite_mask_slot_of_point E x xU
    have b := (mem_point_iff_bit E x xU i ix C cU).mp xC
    rw [fc] at b
    have a := (mem_point_iff_bit E x xU i ix A (hsub _ aF)).mp xA
    have e : c&&&E.f A≠0 := by
      intro h
      have g := congrArg (fun z : ℕ => z.testBit i.val) h
      rw [Nat.testBit_and,b,a] at g
      simp at g
    exact (caseOf _ (List.mem_range.mpr (E.bound _)) (E.allowed _ aF) e).imp
      (fun q => E.inj _ (hsub _ aF) _ rU (q.trans fr.symm))
      (fun q => E.inj _ (hsub _ aF) _ Subset.rfl (q.trans top.symm))
  refine cardinalityWeighted_cut_lift F U C htop hsub hu cU cn ?_ ?_ ?_
  · intro G hn hG lim
    exact lower G hn hG (by rwa [card_sdiff_of_subset cU,hU,cc] at lim)
  · intro A aF aH
    rcases dich _ aF aH with rfl|rfl
    · exact cR
    · exact cU
  · intro y yC
    have yU := (mem_sdiff.mp yC).1
    refine ⟨y,yU,fun _ _ t => t,?_⟩
    let H := F.filter (fun A => ¬Disjoint C A)
    have topH : U∈H := by
      obtain ⟨x,xC⟩ := cn
      exact mem_filter.mpr ⟨htop,fun d => Finset.disjoint_left.mp d xC (cU xC)⟩
    have eq (A : Finset V) (aH : A∈H.erase U) : A=R := by
      obtain ⟨aU,h⟩ := mem_erase.mp aH
      obtain ⟨aF,hit⟩ := mem_filter.mp h
      exact (dich _ aF hit).resolve_right aU
    change 0 ≤ score H y
    unfold score
    rw [← sum_erase_add _ _ topH]
    have topS : contribution y U = (U.card : ℤ) := by simp [contribution,yU]
    by_cases h : R ∈ H.erase U
    · have f : H.erase U = {R} := by
        ext A
        rw [mem_singleton]
        exact ⟨eq A,fun e => e.symm ▸ h⟩
      rw [f,sum_singleton,topS]
      by_cases q : y∈R
      · simp [contribution,q]; positivity
      · simp [contribution,q]
        omega
    · have f : H.erase U = ∅ := eq_empty_iff_forall_notMem.mpr (fun A g => h (eq A g ▸ g))
      rw [f,sum_empty,topS,zero_add]
      positivity

#print axioms cardinalityWeighted_two_upper
end UnionClosedBoundary.FiniteMask
