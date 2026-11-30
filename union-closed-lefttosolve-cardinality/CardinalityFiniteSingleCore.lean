import CardinalityFiniteOmissionLPProof
import CardinalityCutLift

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

theorem full_append (c l : ℕ) : full c ||| (full l <<< c) = full (c+l) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,full_test_nat,Nat.testBit_shiftLeft,full_test_nat]
  by_cases e : c≤j
  · simp [e,full_test_nat,show ¬j<c by omega]
    omega
  · simp [e,show j<c from by omega,show j<c+l by omega]

theorem finite_mask_slot_of_point {n : ℕ} {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (x : V) (xu : x∈U) :
    ∃ i : Fin n, E.f {x} = (2:ℕ)^i.val := by
  have h1 := E.rank {x} (singleton_subset_iff.mpr xu)
  rw [card_singleton] at h1
  obtain ⟨i,ip⟩ := card_eq_one.mp h1
  refine ⟨i,?_⟩
  have e := code_decode n (E.f {x}) (E.bound _)
  rwa [ip,code_singleton,eq_comm] at e

/-- An omission profile with a single block reduces by the entire
(nonempty) core. There is no loss in the upper score because the full
ground set is the only member meeting the core. -/
theorem cardinalityWeighted_finite_single_core
    (n c l : ℕ) (cc : 1≤c) (sz : c+l=n)
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (hU : U.card=n)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (E : OmissionShapeEncoding n F U) (sh : E.shape=[(c,l)])
    (lower : ∀ G : Finset (Finset V), (∃ A∈G, A.Nonempty) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) → (G.biUnion id).card≤l →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  have cN : c≤n := by omega
  have hl : full c < 2^n :=
    (full_lt c).trans_le (Nat.pow_le_pow_right (by decide) cN)
  obtain ⟨C,cU,cCode⟩ := E.surj _ hl
  have co : C.card=c := by
    have r := E.rank _ cU
    have x : code (finiteInterval n 0 c) = full c := by
      rw [finiteInterval_code n 0 c (by omega),Nat.shiftLeft_zero]
    rw [cCode,← x,decode_code,card_finiteInterval n 0 c (by omega)] at r
    exact r.symm
  have Cnon : C.Nonempty := card_pos.mp (by omega)
  have smallC : (U \ C).card = l := by rw [card_sdiff_of_subset cU,hU,co]; omega
  have topOnly (A : Finset V) (aF : A∈F) (h : ¬Disjoint C A) : A=U := by
    obtain ⟨x,xc,xa⟩ := Finset.not_disjoint_iff.mp h
    have xu := cU xc
    obtain ⟨i,e⟩ := finite_mask_slot_of_point E x xu
    have bC := (mem_point_iff_bit E x xu i e C cU).mp xc
    rw [cCode] at bC
    have bA := (mem_point_iff_bit E x xu i e A (hsub _ aF)).mp xa
    have al := E.allowed A aF
    rw [sh] at al
    have h := List.all_eq_true.mp al 0 (by simp)
    have cm : coreMask [(c,l)] 0 = full c := by
      simp [coreMask,NineMask.shapeOffset,blockPrefix]
    have lm : leafMask [(c,l)] 0 = full l <<< c := by
      simp [leafMask,NineMask.shapeOffset,blockPrefix]
    change (((coreMask [(c,l)] 0 ||| leafMask [(c,l)] 0) &&& (full n ^^^ E.f A) == 0) ||
      (coreMask [(c,l)] 0 &&& (full n ^^^ E.f A) == coreMask [(c,l)] 0))=true at h
    rw [cm,lm,full_append,sz] at h
    have zero : full n &&& (full n ^^^ E.f A) = 0 := by
      rcases Bool.or_eq_true_iff.mp h with h|h
      · exact beq_iff_eq.mp h
      · have b := congrArg (fun a : ℕ => a.testBit i.val) (beq_iff_eq.mp h)
        rw [Nat.testBit_and,Nat.testBit_xor,full_test i,bC,bA] at b
        contradiction
    have fullA : E.f A = full n := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases jn : j<n
      · let J : Fin n := ⟨j,jn⟩
        have q : (full n).testBit j = true := full_test J
        have b := congrArg (fun a : ℕ => a.testBit j) zero
        rw [Nat.testBit_and,Nat.testBit_xor,q,Bool.true_and] at b
        cases e : (E.f A).testBit j <;> simp_all
      · have t := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : n≤j)
        rw [Nat.testBit_lt_two_pow ((E.bound A).trans_le t),
            Nat.testBit_lt_two_pow ((full_lt n).trans_le t)]
    have e := E.rank _ (hsub _ aF)
    rw [fullA,← full_is_code,decode_code,card_univ,Fintype.card_fin] at e
    exact eq_of_subset_of_card_le (hsub _ aF) (hU.trans_le e.le)
  refine cardinalityWeighted_cut_lift F U C htop hsub hu cU Cnon ?_ ?_ ?_
  · intro G gn gc gcap
    exact lower G gn gc (smallC ▸ gcap)
  · intro A aF e
    rw [topOnly A aF e]
    exact cU
  · intro x xC
    have xU := (mem_sdiff.mp xC).1
    refine ⟨x,xU,fun _ _ t => t,?_⟩
    have e : F.filter (fun A => ¬Disjoint C A) = {U} := by
      ext A
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨aF,d⟩
        exact topOnly _ aF d
      · rintro rfl
        obtain ⟨y,yC⟩ := Cnon
        exact ⟨htop,fun d => Finset.disjoint_left.mp d yC (cU yC)⟩
    rw [e]
    simp [score,contribution,xU]

#print axioms cardinalityWeighted_finite_single_core
end UnionClosedBoundary.FiniteMask
