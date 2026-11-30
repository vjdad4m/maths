import CardinalityFiniteRewire

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

variable {n : ℕ}

theorem rewire_mask_bit (p : MaskRewire n) (h : rewireValid p) (a : ℕ) (i : Fin n) :
    (rewireMask p a).testBit (rewireFn p i).val = a.testBit i.val := by
  apply Bool.eq_iff_iff.mpr
  rw [rewireMask_ref]
  have e (b : ℕ) (j : Fin n) : b.testBit j.val = true ↔ j∈decode n b :=
    ⟨fun x => mem_filter.mpr ⟨mem_univ _,x⟩,fun x => (mem_filter.mp x).2⟩
  rw [e,e,decode_code,mem_image]
  constructor
  · rintro ⟨z,zs,g⟩
    exact (List.nodup_ofFn.mp h g) ▸ zs
  · exact fun x => ⟨i,x,rfl⟩

theorem rewire_mask_and (p : MaskRewire n) (h : rewireValid p) (a b : ℕ) :
    rewireMask p (a &&& b) = rewireMask p a &&& rewireMask p b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases jj : j<n
  · obtain ⟨i,ii⟩ := (Finite.surjective_of_injective (List.nodup_ofFn.mp h)) (⟨j,jj⟩ : Fin n)
    have e : (rewireFn p i).val = j := congrArg Fin.val ii
    rw [← e,rewire_mask_bit p h,Nat.testBit_and,Nat.testBit_and,rewire_mask_bit p h,rewire_mask_bit p h]
  · have z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : n≤j)
    rw [Nat.testBit_and,Nat.testBit_lt_two_pow ((rewire_bound p (a &&& b)).trans_le z),
      Nat.testBit_lt_two_pow ((rewire_bound p a).trans_le z)]
    rfl

theorem rewire_mask_top_xor (p : MaskRewire n) (h : rewireValid p) (a : ℕ) :
    rewireMask p (full n ^^^ a) = full n ^^^ rewireMask p a := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases jj : j<n
  · obtain ⟨i,ii⟩ := (Finite.surjective_of_injective (List.nodup_ofFn.mp h)) (⟨j,jj⟩ : Fin n)
    have e : (rewireFn p i).val = j := congrArg Fin.val ii
    rw [← e,rewire_mask_bit p h,Nat.testBit_xor,Nat.testBit_xor,rewire_mask_bit p h,
      full_test i,full_test (rewireFn p i)]
  · have z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : n≤j)
    rw [Nat.testBit_xor,Nat.testBit_lt_two_pow ((rewire_bound p (full n ^^^ a)).trans_le z),
      Nat.testBit_lt_two_pow ((full_lt n).trans_le z),
      Nat.testBit_lt_two_pow ((rewire_bound p a).trans_le z)]
    rfl

theorem rewire_mask_zero (p : MaskRewire n) : rewireMask p 0 = 0 := by
  rw [rewireMask_ref]
  have h : decode n 0 = ∅ := by ext i; simp [decode]
  rw [h,image_empty,code_empty]

theorem rewire_mask_top (p : MaskRewire n) (h : rewireValid p) :
    rewireMask p (full n) = full n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases q : j<n
  · obtain ⟨i,hi⟩ := (Finite.surjective_of_injective (List.nodup_ofFn.mp h)) (⟨j,q⟩ : Fin n)
    have e : (rewireFn p i).val = j := congrArg Fin.val hi
    rw [← e,rewire_mask_bit p h,full_test i,full_test (rewireFn p i)]
  · have z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : n≤j)
    rw [Nat.testBit_lt_two_pow ((rewire_bound p _).trans_le z),
      Nat.testBit_lt_two_pow ((full_lt n).trans_le z)]

def shapeRegionMask (s : OmissionShape) (k : ℕ) := coreMask s k ||| leafMask s k

def shapeFootprint (s : OmissionShape) : List (ℕ×ℕ) :=
  (List.range s.length).map fun i => (coreMask s i,shapeRegionMask s i)

def footprintRelabel (p : MaskRewire n) (x : ℕ×ℕ) : ℕ×ℕ :=
  (rewireMask p x.1,rewireMask p x.2)

def shapeOrbitValid (s : OmissionShape) (p : MaskRewire n) : Prop :=
  rewireFits (shapeCoatoms n s) (shapeCoatoms n s) p ∧
  ((shapeFootprint s).map (footprintRelabel p)).toFinset = (shapeFootprint s).toFinset

instance (s : OmissionShape) (p : MaskRewire n) : Decidable (shapeOrbitValid s p) := by
  unfold shapeOrbitValid
  infer_instance

theorem orbit_preserves_allowed (s : OmissionShape) (p : MaskRewire n) (hp : shapeOrbitValid s p)
    (a : ℕ) (ha : allowsShape n s a = true) : allowsShape n s (rewireMask p a) = true := by
  apply List.all_eq_true.mpr
  intro j hh
  have aJ : (coreMask s j,shapeRegionMask s j) ∈ (shapeFootprint s).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hh,rfl⟩)
  rw [← hp.2] at aJ
  obtain ⟨x,hx,xe⟩ := List.mem_map.mp (List.mem_toFinset.mp aJ)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have ce : rewireMask p (coreMask s i) = coreMask s j := congrArg Prod.fst xe
  have re : rewireMask p (shapeRegionMask s i) = shapeRegionMask s j := congrArg Prod.snd xe
  have h := List.all_eq_true.mp ha i hi
  have valid := hp.1.1
  change ((shapeRegionMask s j &&& (full n ^^^ rewireMask p a) == 0) ||
    (coreMask s j &&& (full n ^^^ rewireMask p a) == coreMask s j)) = true
  rw [← ce,← re,← rewire_mask_top_xor p valid,← rewire_mask_and p valid,← rewire_mask_and p valid]
  rcases Bool.or_eq_true_iff.mp h with u|u
  · exact Bool.or_eq_true_iff.mpr (Or.inl
      (beq_iff_eq.mpr ((congrArg (rewireMask p) (beq_iff_eq.mp u)).trans (rewire_mask_zero p))))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr (congrArg (rewireMask p) (beq_iff_eq.mp u))))

noncomputable def orbitEncoding {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (p : MaskRewire n) (hp : shapeOrbitValid E.shape p) :
    OmissionShapeEncoding n F U := by
  classical
  let H := shapeCoatoms n E.shape
  let g := rewireMask p ∘ E.f
  have q := rewire_encoding_on (F.filter (fun A => A.card+1=n)) U E.f p H H hp.1
    E.bound E.rank E.surj E.join E.inj E.octic
  have known : (shapeKnown n E.shape).toFinset ⊆ F.image g := by
    intro a ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with e|other
    · have f := E.known (List.mem_toFinset.mpr (List.mem_cons_self : full n ∈shapeKnown n E.shape))
      obtain ⟨A,aF,aFull⟩ := mem_image.mp f
      refine mem_image.mpr ⟨A,aF,?_⟩
      dsimp [g,Function.comp]
      rw [aFull,rewire_mask_top p hp.1.1,← e]
    · obtain ⟨A,aF,h⟩ := mem_image.mp ((q.2.2.2.2.2 a).mp other)
      exact mem_image.mpr ⟨A,(mem_filter.mp aF).1,h⟩
  exact ⟨E.shape,E.size,E.pos,E.order,g,q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,
     fun A h => orbit_preserves_allowed E.shape p hp _ (E.allowed A h),q.2.2.2.2.2,known⟩

theorem orbitEncoding_shape {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} {U : Finset V} (E : OmissionShapeEncoding n F U)
    (p : MaskRewire n) (hp : shapeOrbitValid E.shape p) :
    (orbitEncoding E p hp).shape = E.shape := rfl

theorem orbitEncoding_f {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} {U : Finset V} (E : OmissionShapeEncoding n F U)
    (p : MaskRewire n) (hp : shapeOrbitValid E.shape p) (A : Finset V) :
    (orbitEncoding E p hp).f A = rewireMask p (E.f A) := rfl

theorem orbitEncoding_value {V : Type*} [DecidableEq V]
    {F : Finset (Finset V)} {U : Finset V} (E : OmissionShapeEncoding n F U)
    (p : MaskRewire n) (hp : shapeOrbitValid E.shape p) (a : ℕ) (ha : a<2^n) :
    lpFamilyValue F (orbitEncoding E p hp).f (rewireMask p a) = lpFamilyValue F E.f a := by
  classical
  have e : rewireMask p a ∈ F.image (orbitEncoding E p hp).f ↔ a∈F.image E.f := by
    constructor
    · intro h
      obtain ⟨A,aF,z⟩ := mem_image.mp h
      rw [orbitEncoding_f] at z
      exact mem_image.mpr ⟨A,aF,rewire_inj p hp.1.1 (E.bound _) ha z⟩
    · intro h
      obtain ⟨A,aF,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨A,aF,orbitEncoding_f ..⟩
  simp only [lpFamilyValue,e]

#print axioms orbit_preserves_allowed
#print axioms orbitEncoding_value
end UnionClosedBoundary.FiniteMask
