import CardinalityFiniteOmissionLP

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def lpFamilyValue (F : Finset (Finset V)) (f : Finset V → ℕ) (a : ℕ) : ℤ :=
  if a ∈ F.image f then 1 else 0

theorem point_of_slot {n : ℕ} (F : Finset (Finset V)) (U : Finset V)
    (E : OmissionShapeEncoding n F U) (i : Fin n) :
    ∃ x ∈ U, E.f {x} = 2^i.val := by
  have l : (2:ℕ)^i.val < 2^n := Nat.pow_lt_pow_right (by decide) i.isLt
  obtain ⟨A,aU,e⟩ := E.surj _ l
  have rr := E.rank _ aU
  have q : decode n (2^i.val) = {i} := by
    rw [← code_singleton i,decode_code]
  rw [e,q,card_singleton] at rr
  obtain ⟨x,rfl⟩ := card_eq_one.mp rr.symm
  exact ⟨x,aU (mem_singleton_self x),e⟩

private theorem slot_or_iff {n : ℕ} (i : Fin n) (a : ℕ) :
    2^i.val ||| a = a ↔ a.testBit i.val = true := by
  constructor
  · intro h
    have t := congrArg (fun z : ℕ => z.testBit i.val) h
    rwa [Nat.testBit_or,Nat.testBit_two_pow,decide_eq_true rfl,Bool.true_or,eq_comm] at t
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    by_cases e : i.val=j
    · subst j; simp [h]
    · simp [e]

theorem mem_point_iff_bit {n : ℕ} {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (x : V) (xu : x ∈ U) (i : Fin n)
    (xi : E.f {x} = 2^i.val) (A : Finset V) (aU : A ⊆ U) :
    x ∈ A ↔ (E.f A).testBit i.val = true := by
  rw [← slot_or_iff,← xi,← E.join]
  constructor
  · intro h
    have e : ({x} : Finset V) ∪ A = A := union_eq_right.mpr (singleton_subset_iff.mpr h)
    rw [e]
  · intro h
    have eq := E.inj _ (union_subset (singleton_subset_iff.mpr xu) aU) _ aU h
    exact eq ▸ mem_union_left A (mem_singleton_self x)

set_option maxHeartbeats 900000 in
/-- If a family is a counterexample, the selected shape and its exact
membership vector satisfy each permitted linear inequality. -/
noncomputable def model_of_omission_family {n : ℕ}
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding n F U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (H : List ℕ) (hH : H.toFinset ⊆ F.image E.f)
    (bad : ∀ x : V, score F x < 0) (S : List (ℕ×Bool))
    (fixed : ∀ a b, (a,b)∈S → lpFamilyValue F E.f a = if b then 1 else 0) :
    ShapeLPModel n E.shape H S := by
  classical
  let K := F.image E.f
  let v := lpFamilyValue F E.f
  have vbin (a : ℕ) : v a=0 ∨ v a=1 := by
    by_cases h : a ∈ K
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have rang : K ⊆ range (2^n) := by
    intro a aK
    obtain ⟨A,_,rfl⟩ := mem_image.mp aK
    exact mem_range.mpr (E.bound A)
  have formal (a : ℕ) (aK : a∈K) : shapeLPSlot n E.shape a=true := by
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aK
    by_cases h : A.Nonempty
    · simp [shapeLPSlot,rank,E.rank _ (hsub _ aF),hmin _ aF h,E.allowed _ aF]
    · have half : (decode n (E.f A)).card=0 := by
        rw [E.rank _ (hsub _ aF),not_nonempty_iff_eq_empty.mp h,card_empty]
      have emp := card_eq_zero.mp half
      have z := code_decode n (E.f A) (E.bound A)
      rw [emp,code_empty] at z
      simp [shapeLPSlot,z.symm]
  have zero (a : ℕ) (h : shapeLPSlot n E.shape a=false) : v a=0 := by
    have k : a∉K := fun x => Bool.noConfusion (h.symm.trans (formal _ x))
    exact if_neg k
  have vmem (a : ℕ) (h : a∈K) : v a = 1 := if_pos h
  have vnot (a : ℕ) (h : a∉K) : v a = 0 := if_neg h
  have closed (a b : ℕ) (_ : a<2^n) (_ : b<2^n) : v a+v b-v (a ||| b)≤1 := by
    by_cases ha : a∈K <;> by_cases hb : b∈K
    · obtain ⟨A,aF,rfl⟩ := mem_image.mp ha
      obtain ⟨B,bF,rfl⟩ := mem_image.mp hb
      have h : E.f A ||| E.f B ∈ K := E.join A B ▸ mem_image_of_mem E.f (hu _ aF _ bF)
      rw [vmem _ (mem_image_of_mem E.f aF),vmem _ (mem_image_of_mem E.f bF),vmem _ h]
      decide
    · rw [vmem _ ha,vnot _ hb]
      rcases vbin (a ||| b) with h|h <;> omega
    · rw [vnot _ ha,vmem _ hb]
      rcases vbin (a ||| b) with h|h <;> omega
    · rw [vnot _ ha,vnot _ hb]
      rcases vbin (a ||| b) with h|h <;> omega
  have sumsOnK (g : ℕ → ℤ) : lpEval n v g = ∑ a ∈ K, g a := by
    unfold lpEval
    rw [← sum_subset rang (fun u _ hu => by rw [vnot u hu,mul_zero])]
    exact sum_congr rfl (fun a ha => by rw [vmem a ha,mul_one])
  have bScore (i : Fin n) : lpEval n v (singletonMaskScore i) ≤ -1 := by
    obtain ⟨x,xu,xi⟩ := point_of_slot F U E i
    rw [sumsOnK]
    unfold K
    rw [sum_image (fun _ a _ b e => E.inj _ (hsub _ a) _ (hsub _ b) e)]
    have scoreEq : (∑ a ∈ F, singletonMaskScore i (E.f a)) = score F x := by
      unfold score
      apply sum_congr rfl
      intro A aF
      have bit := mem_point_iff_bit E x xu i xi A (hsub _ aF)
      by_cases e : x∈A
      · simp [singletonMaskScore,rank,contribution,e,bit.mp e,E.rank _ (hsub _ aF)]
      · have k : (E.f A).testBit i.val = false := by
          have w : (E.f A).testBit i.val ≠ true := fun h => e (bit.mpr h)
          cases h : (E.f A).testBit i.val <;> simp_all
        simp [singletonMaskScore,rank,contribution,e,k,E.rank _ (hsub _ aF)]
        omega
    rw [scoreEq]
    have e := bad x
    omega
  exact ⟨v,vbin,zero,closed,fun a ha => vmem a (hH (List.mem_toFinset.mpr ha)),bScore,fixed⟩

theorem cardinalityWeighted_shape_LP {n : ℕ} {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (H : List ℕ) (hH : H.toFinset ⊆ F.image E.f)
    (L : ShapeLPCombo n) (h : lpPass E.shape H [] L) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_contra! n
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (n x)) ((score_nonneg_iff F x).mp hx))
  exact shapeLP_check_sound L h (model_of_omission_family F U E hsub hu hmin H hH neg []
    (fun _ _ hc => False.elim (List.not_mem_nil hc)))

#print axioms cardinalityWeighted_shape_LP
end UnionClosedBoundary.FiniteMask
