import CardinalityNineOmissionMaskBits
import CardinalityNineCutLift

namespace UnionClosedBoundary.NineMask
open Finset

def shapeDom (s : OmissionShape) (i j : Fin 9) : Prop :=
  i=j ∨ ∃ k ∈ List.range s.length,
    (shapeCoreMask s k).testBit i.val = true ∧ (shapeRegionMask s k).testBit j.val = true

instance (s : OmissionShape) (i j : Fin 9) : Decidable (shapeDom s i j) := by unfold shapeDom; infer_instance

def upperHas (s : OmissionShape) (k a : ℕ) : Prop :=
  shapeRegionMask s k &&& a = shapeRegionMask s k

instance (s : OmissionShape) (k a : ℕ) : Decidable (upperHas s k a) := by unfold upperHas; infer_instance

def upperKnown (s : OmissionShape) (k : ℕ) (H : List ℕ) : Finset ℕ :=
  H.toFinset.filter (upperHas s k)

def upperAllowed (s : OmissionShape) (k : ℕ) : Finset ℕ :=
  (range 512).filter (fun a => shapeAllows s a = true ∧ upperHas s k a)

def singletonMaskScore (i : Fin 9) (a : ℕ) : ℤ :=
  if a.testBit i.val then (width a : ℤ) else -((width a : ℤ)+1)

def upperGuaranteed (s : OmissionShape) (k : ℕ) (H : List ℕ) (i : Fin 9) : ℤ :=
  (∑ a ∈ upperKnown s k H, singletonMaskScore i a) +
    (∑ a ∈ upperAllowed s k \ upperKnown s k H, min 0 (singletonMaskScore i a))

def shapeCutPass (s : OmissionShape) (k : ℕ) (H : List ℕ) : Prop :=
  k < s.length ∧ shapeCoreMask s k < 512 ∧ shapeRegionMask s k < 512 ∧ 0 < width (shapeCoreMask s k) ∧
  ∀ i : Fin 9, (shapeCoreMask s k).testBit i.val = false →
    ∃ j : Fin 9, shapeDom s i j ∧ 0 ≤ upperGuaranteed s k H j

instance (s : OmissionShape) (k : ℕ) (H : List ℕ) : Decidable (shapeCutPass s k H) := by
  unfold shapeCutPass
  infer_instance

private theorem allowed_upper_mask (s : OmissionShape) (k a : ℕ) (hk : k < s.length)
    (hR : shapeRegionMask s k < 512) (al : shapeAllows s a = true)
    (i : Fin 9) (c : (shapeCoreMask s k).testBit i.val = true) (ai : a.testBit i.val = true) :
    upperHas s k a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases jj : j<9
  · let J : Fin 9 := ⟨j,jj⟩
    by_cases b : (shapeRegionMask s k).testBit j = true
    · have e := shapeAllows_bit_implication s a k hk al i J c b ai
      simp [b,e,J]
    · have e : (shapeRegionMask s k).testBit j = false := by
        cases h : (shapeRegionMask s k).testBit j <;> simp_all
      rw [e]
      rfl
  · have cap := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 9≤j)
    rw [Nat.testBit_lt_two_pow (hR.trans_le cap)]
    rfl

private theorem allowed_upper_bit (s : OmissionShape) (k a : ℕ) (h : upperHas s k a)
    (i : Fin 9) (c : (shapeCoreMask s k).testBit i.val = true) : a.testBit i.val = true := by
  have t := congrArg (fun x : ℕ => x.testBit i.val) h
  change ((shapeRegionMask s k) &&& a).testBit i.val = (shapeRegionMask s k).testBit i.val at t
  rwa [Nat.testBit_and,shape_core_bit_region s k i c,Bool.true_and] at t

set_option maxHeartbeats 700000 in
/-- The upper score check can use known sets, including any known octics
inside the selected cut. The lower section is delegated to the already
verified theorem on at most eight points. -/
theorem cardinalityWeighted_nine_shape_cut {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (u9 : U.card=9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (D : OmissionShapeEncoding F U) (H : List ℕ) (known : H.toFinset ⊆ F.image D.f)
    (k : ℕ) (check : shapeCutPass D.shape k H) :
    ∃ y : V, (∑ A ∈ F.filter (fun A => y ∉ A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => y ∈ A), A.card := by
  classical
  obtain ⟨hk,cb,rb,cp,checked⟩ := check
  obtain ⟨C,cU,cCode⟩ := D.surj (shapeCoreMask D.shape k) cb
  have cc : C.Nonempty := card_pos.mp ((cCode ▸ D.rank C cU) ▸ cp)
  have upper (A : Finset V) (aF : A ∈ F) (aC : ¬Disjoint C A) :
      upperHas D.shape k (D.f A) := by
    obtain ⟨x,xC,xA⟩ := Finset.not_disjoint_iff.mp aC
    have xU := cU xC
    obtain ⟨i,ix⟩ := slot_of_point F U D x xU
    have hc := (mem_point_iff_bit D x xU i ix C cU).mp xC
    rw [cCode] at hc
    have ha := (mem_point_iff_bit D x xU i ix A (hsub _ aF)).mp xA
    exact allowed_upper_mask D.shape k _ hk rb (D.allowed _ aF) i hc ha
  have whole (A : Finset V) (aF : A ∈ F) (aC : upperHas D.shape k (D.f A)) : C ⊆ A := by
    intro x xc
    have xU := cU xc
    obtain ⟨i,ix⟩ := slot_of_point F U D x xU
    have hc := (mem_point_iff_bit D x xU i ix C cU).mp xc
    rw [cCode] at hc
    exact (mem_point_iff_bit D x xU i ix A (hsub _ aF)).mpr (allowed_upper_bit D.shape k _ aC i hc)
  refine cardinalityWeighted_nine_cut_lift F U C htop u9 hsub hu cU cc
    (fun A aF e => whole _ aF (upper _ aF e)) ?_
  intro x xC
  obtain ⟨xu,nc⟩ := mem_sdiff.mp xC
  obtain ⟨i,ix⟩ := slot_of_point F U D x xu
  have iC : (shapeCoreMask D.shape k).testBit i.val = false := by
    have h : (D.f C).testBit i.val ≠ true := fun h => nc ((mem_point_iff_bit D x xu i ix C cU).mpr h)
    rw [cCode] at h
    cases e : (shapeCoreMask D.shape k).testBit i.val <;> simp_all
  obtain ⟨j,dom,gain⟩ := checked i iC
  obtain ⟨y,yu,jy⟩ := point_of_slot F U D j
  refine ⟨y,yu,?_,?_⟩
  · intro A aF ha
    have aU := hsub _ aF
    have ab := (mem_point_iff_bit D x xu i ix A aU).mp ha
    apply (mem_point_iff_bit D y yu j jy A aU).mpr
    rcases dom with e|⟨t,tt,tc,tr⟩
    · rwa [← e]
    · exact shapeAllows_bit_implication D.shape _ t (List.mem_range.mp tt) (D.allowed _ aF) i j tc tr ab
  let High := F.filter (fun A => ¬Disjoint C A)
  let K := High.image D.f
  let J := upperKnown D.shape k H
  let M := upperAllowed D.shape k
  have highA : K ⊆ M := by
    intro a ha
    obtain ⟨A,aH,rfl⟩ := mem_image.mp ha
    obtain ⟨aF,nc⟩ := mem_filter.mp aH
    exact mem_filter.mpr ⟨mem_range.mpr (D.bound _),D.allowed _ aF,upper _ aF nc⟩
  have knownA : J ⊆ K := by
    intro a ha
    obtain ⟨h,inR⟩ := mem_filter.mp ha
    obtain ⟨A,aF,rfl⟩ := mem_image.mp (known h)
    have ca := whole _ aF inR
    obtain ⟨z,zc⟩ := cc
    exact mem_image_of_mem _ (mem_filter.mpr ⟨aF,fun d => Finset.disjoint_left.mp d zc (ca zc)⟩)
  have scoreEncode : score High y = ∑ a ∈ K, singletonMaskScore j a := by
    unfold score K
    rw [sum_image (fun _ a _ b e => D.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)]
    apply sum_congr rfl
    intro A aH
    have inA := mem_point_iff_bit D y yu j jy A (hsub _ (mem_filter.mp aH).1)
    by_cases e : y∈A
    · simp [contribution,e,singletonMaskScore,inA.mp e,D.rank _ (hsub _ (mem_filter.mp aH).1)]
    · have p : (D.f A).testBit j.val = false := by
        have f : (D.f A).testBit j.val ≠ true := fun h => e (inA.mpr h)
        cases h : (D.f A).testBit j.val <;> simp_all
      simp [contribution,e,singletonMaskScore,p,D.rank _ (hsub _ (mem_filter.mp aH).1)]; omega
  have major : (∑ a ∈ M \ J, min 0 (singletonMaskScore j a)) ≤
      ∑ a ∈ K \ J, singletonMaskScore j a := by
    have sub : K \ J ⊆ M \ J := fun a ha =>
      mem_sdiff.mpr ⟨highA (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
    calc
      _ ≤ ∑ a ∈ K \ J, min 0 (singletonMaskScore j a) := by
        have h := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ =>
          show 0 ≤ -(min 0 (singletonMaskScore j a)) from neg_nonneg.mpr (min_le_left ..))
        simp only [sum_neg_distrib,neg_le_neg_iff] at h
        exact h
      _ ≤ _ := sum_le_sum (fun _ _ => min_le_right ..)
  have e := sum_sdiff (f := singletonMaskScore j) knownA
  change 0 ≤ score High y
  change 0 ≤ (∑ a ∈ J, singletonMaskScore j a) +
    (∑ a ∈ M \ J, min 0 (singletonMaskScore j a)) at gain
  rw [scoreEncode]
  omega

#print axioms cardinalityWeighted_nine_shape_cut
end UnionClosedBoundary.NineMask
