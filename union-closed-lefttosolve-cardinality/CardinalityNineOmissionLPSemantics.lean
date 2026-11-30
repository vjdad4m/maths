import CardinalityNineOmissionLP

namespace UnionClosedBoundary.NineMask
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def lpFamilyValue (F : Finset (Finset V)) (f : Finset V → ℕ) (a : ℕ) : ℤ :=
  if a ∈ F.image f then 1 else 0

set_option maxHeartbeats 900000 in
/-- If a family is a counterexample, the selected shape and its exact
membership vector satisfy each permitted linear inequality. -/
noncomputable def model_of_omission_family
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding F U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (H : List ℕ) (hH : H.toFinset ⊆ F.image E.f) (sMin : ℕ)
    (h5 : 1 ≤ (F.filter (fun A => A.card=5)).card)
    (h6 : sMin ≤ (F.filter (fun A => A.card=6)).card)
    (h7 : 2 ≤ (F.filter (fun A => A.card=7)).card)
    (bad : ∀ x : V, score F x < 0) (S : List (ℕ×Bool))
    (fixed : ∀ a b, (a,b)∈S → lpFamilyValue F E.f a = if b then 1 else 0) :
    ShapeLPModel E.shape H sMin S := by
  classical
  let K := F.image E.f
  let v := lpFamilyValue F E.f
  have vbin (a : ℕ) : v a=0 ∨ v a=1 := by
    by_cases h : a ∈ K
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have rang : K ⊆ range 512 := by
    intro a aK
    obtain ⟨A,_,rfl⟩ := mem_image.mp aK
    exact mem_range.mpr (E.bound A)
  have formal (a : ℕ) (aK : a∈K) : shapeLPSlot E.shape a=true := by
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aK
    by_cases h : A.Nonempty
    · simp [shapeLPSlot,E.rank _ (hsub _ aF),hmin _ aF h,E.allowed _ aF]
    · have half : width (E.f A)=0 := by
        rw [E.rank _ (hsub _ aF),not_nonempty_iff_eq_empty.mp h,card_empty]
      simp [shapeLPSlot,widthZero _ (E.bound A) half]
  have zero (a : ℕ) (h : shapeLPSlot E.shape a=false) : v a=0 := by
    have k : a∉K := fun x => Bool.noConfusion (h.symm.trans (formal _ x))
    exact if_neg k
  have vmem (a : ℕ) (h : a∈K) : v a = 1 := if_pos h
  have vnot (a : ℕ) (h : a∉K) : v a = 0 := if_neg h
  have closed (a b : ℕ) (_ : a<512) (_ : b<512) : v a+v b-v (a ||| b)≤1 := by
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
  have sumsOnK (g : ℕ → ℤ) : lpEval v g = ∑ a ∈ K, g a := by
    unfold lpEval
    rw [← sum_subset rang (fun u _ hu => by rw [vnot u hu,mul_zero])]
    exact sum_congr rfl (fun a ha => by rw [vmem a ha,mul_one])
  have bScore (i : Fin 9) : lpEval v (singletonMaskScore i) ≤ -1 := by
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
      · simp [singletonMaskScore,contribution,e,bit.mp e,E.rank _ (hsub _ aF)]
      · have k : (E.f A).testBit i.val = false := by
          have w : (E.f A).testBit i.val ≠ true := fun h => e (bit.mpr h)
          cases h : (E.f A).testBit i.val <;> simp_all
        simp [singletonMaskScore,contribution,e,k,E.rank _ (hsub _ aF)]
        omega
    rw [scoreEq]
    have e := bad x
    omega
  have rs (r : ℕ) : (∑ a ∈ (range 512).filter (fun a => width a=r), v a) =
      ((F.filter (fun A => A.card = r)).card : ℤ) := by
    let X := (F.filter (fun A => A.card=r)).image E.f
    have xe : X = K.filter (fun a => width a=r) := by
      ext a
      constructor
      · intro x
        obtain ⟨A,aX,rfl⟩ := mem_image.mp x
        obtain ⟨aF,ar⟩ := mem_filter.mp aX
        exact mem_filter.mpr ⟨mem_image_of_mem _ aF,(E.rank _ (hsub _ aF)).trans ar⟩
      · intro y
        obtain ⟨yK,yr⟩ := mem_filter.mp y
        obtain ⟨A,aF,rfl⟩ := mem_image.mp yK
        exact mem_image_of_mem _ (mem_filter.mpr ⟨aF,(E.rank _ (hsub _ aF)).symm.trans yr⟩)
    have xR : X ⊆ (range 512).filter (fun a => width a=r) := by
      rw [xe]
      exact fun a ha => mem_filter.mpr ⟨rang (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    rw [← sum_subset xR (fun a hr no => vnot a (fun hk => no (xe.symm ▸ mem_filter.mpr ⟨hk,(mem_filter.mp hr).2⟩)))]
    have e : (∑ a ∈ X, v a) = ∑ _ ∈ X, (1:ℤ) :=
      sum_congr rfl (fun a h => vmem a ((mem_filter.mp (xe ▸ h)).1))
    rw [e,sum_const,nsmul_eq_mul,mul_one]
    unfold X
    rw [card_image_of_injOn (fun _ a _ b eq => E.inj _ (hsub _ (mem_filter.mp a).1)
      _ (hsub _ (mem_filter.mp b).1) eq)]
  refine ⟨v,vbin,zero,closed,fun a ha => vmem a (hH (List.mem_toFinset.mpr ha)),bScore,?_,fixed⟩
  intro r
  rw [rs]
  unfold lpRankMinimum
  split
  · next h => subst r; exact_mod_cast h5
  split
  · next h => subst r; exact_mod_cast h6
  split
  · next h => subst r; exact_mod_cast h7
  · positivity

theorem cardinalityWeighted_shape_LP {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding F U) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (H : List ℕ) (hH : H.toFinset ⊆ F.image E.f) (sMin : ℕ)
    (h5 : 1 ≤ (F.filter (fun A => A.card=5)).card)
    (h6 : sMin ≤ (F.filter (fun A => A.card=6)).card)
    (h7 : 2 ≤ (F.filter (fun A => A.card=7)).card)
    (L : ShapeLPCombo) (h : lpPass E.shape H sMin [] L) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_contra! n
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (n x)) ((score_nonneg_iff F x).mp hx))
  exact shapeLP_check_sound L h (model_of_omission_family F U E hsub hu hmin H hH sMin h5 h6 h7 neg []
    (fun _ _ hc => False.elim (List.not_mem_nil hc)))

#print axioms cardinalityWeighted_shape_LP
end UnionClosedBoundary.NineMask
