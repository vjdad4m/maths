import CardinalityFiniteOmissionLPProof
import CardinalityCutLift
import CardinalityEightComplete

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- If ten points form one block whose core has size two, then every
family member meeting the core is the full set. All other members
are handled by the unconditional eight-point theorem. -/
theorem cardinalityWeighted_ten_single_core
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card=10)
    (hsub : ∀ A ∈ F, A⊆U) (hu : ∀ A ∈ F, ∀ B ∈ F, A∪B∈F)
    (E : OmissionShapeEncoding 10 F U) (shape : E.shape=[(2,8)]) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  obtain ⟨C,cU,cCode⟩ := E.surj 3 (by decide)
  have c2 : C.card=2 := by
    have r := E.rank _ cU
    rw [cCode] at r
    exact r.symm.trans (by decide +kernel)
  have cn : C.Nonempty := card_pos.mp (by omega)
  have r8 : (U \ C).card = 8 := by rw [card_sdiff_of_subset cU,hU,c2]
  have topMask : ∀ i : Fin 10, (1023:ℕ).testBit i.val=true := full_test
  have upper (A : Finset V) (aF : A ∈ F) (d : ¬Disjoint C A) : A=U := by
    obtain ⟨x,xc,xa⟩ := Finset.not_disjoint_iff.mp d
    have xu := cU xc
    have h1 := E.rank {x} (singleton_subset_iff.mpr xu)
    rw [card_singleton] at h1
    obtain ⟨i,ip⟩ := card_eq_one.mp h1
    have ix : E.f {x} = 2^i.val := by
      have e := code_decode 10 (E.f {x}) (E.bound _)
      rw [ip,code_singleton] at e
      exact e.symm
    have qC := (mem_point_iff_bit E x xu i ix C cU).mp xc
    rw [cCode] at qC
    have bA := (mem_point_iff_bit E x xu i ix A (hsub _ aF)).mp xa
    have al := E.allowed A aF
    rw [shape] at al
    have h := List.all_eq_true.mp al 0 (by simp)
    change ((1023 &&& (1023 ^^^ E.f A) == 0) || (3 &&& (1023 ^^^ E.f A) == 3)) = true at h
    have left : 1023 &&& (1023 ^^^ E.f A) = 0 := by
      rcases Bool.or_eq_true_iff.mp h with h|h
      · exact beq_iff_eq.mp h
      · have e := congrArg (fun m : ℕ => m.testBit i.val) (beq_iff_eq.mp h)
        rw [Nat.testBit_and,Nat.testBit_xor,qC,topMask,bA] at e
        contradiction
    have fullA : E.f A = 1023 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases j10 : j < 10
      · let v : Fin 10 := ⟨j,j10⟩
        have top : (1023:ℕ).testBit j=true := topMask v
        have z := congrArg (fun m : ℕ => m.testBit j) left
        rw [Nat.testBit_and,Nat.testBit_xor,top,Bool.true_and] at z
        cases e : (E.f A).testBit j <;> simp_all
      · have t := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 10≤j)
        rw [Nat.testBit_lt_two_pow ((E.bound A).trans_le t),
          Nat.testBit_lt_two_pow ((show (1023:ℕ)<2^10 by decide).trans_le t)]
    have e := E.rank A (hsub _ aF)
    rw [fullA] at e
    have r : (decode 10 1023).card=10 := by decide +kernel
    exact eq_of_subset_of_card_le (hsub _ aF) (hU.trans_le ((e.symm.trans r).ge))
  refine cardinalityWeighted_cut_lift F U C htop hsub hu cU cn ?_ ?_ ?_
  · intro G ne close cap
    exact cardinalityWeighted_eight G ne close (r8 ▸ cap)
  · intro A aF e
    rw [upper A aF e]
    exact cU
  · intro x xc
    have xu := (mem_sdiff.mp xc).1
    refine ⟨x,xu,fun _ _ h => h,?_⟩
    have e : F.filter (fun A => ¬Disjoint C A) = {U} := by
      ext A
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨aF,d⟩
        exact upper _ aF d
      · rintro rfl
        exact ⟨htop,fun d => Finset.disjoint_left.mp d (cn.choose_spec) (cU cn.choose_spec)⟩
    rw [e]
    simp [score,contribution,xu]

#print axioms cardinalityWeighted_ten_single_core
end UnionClosedBoundary.FiniteMask
