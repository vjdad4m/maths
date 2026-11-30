import CardinalityNineOmissionShape

namespace UnionClosedBoundary.NineMask
open Finset

def shapeStock (s : OmissionShape) (r : ℕ) : List ℕ :=
  (List.range 512).filter fun a => width a==r && shapeAllows s a

def shapeDebitGroups (H : List ℕ) (s : OmissionShape) (q : ℕ) : List (List ℕ) :=
  ((List.range 512).filter fun a =>
    decide (3 ≤ width a) && !(H.contains a) && decide (maskScore q a < 0) &&
    shapeAllows s a).map fun a => [a]

def shapeWin (s : OmissionShape) (H : List ℕ) (q : ℕ) : Prop :=
  q < 512 ∧ H.Nodup ∧
    (groupsDebit (debit q) (shapeDebitGroups H s q) : ℤ) < (H.map (maskScore q)).sum

instance (s : OmissionShape) (H : List ℕ) (q : ℕ) : Decidable (shapeWin s H q) := by
  unfold shapeWin
  infer_instance

theorem shapeWin_certificate (s : OmissionShape) (H : List ℕ) (q : ℕ) (h : shapeWin s H q) :
    profileCertificate H (shapeAllows s) true q (shapeDebitGroups H s q) := by
  refine ⟨h.1,h.2.1,?_,?_,h.2.2⟩
  · apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨aR,af⟩ := List.mem_filter.mp ha
    have hg : (decide (3 ≤ width a) && !(H.contains a) && decide (maskScore q a < 0) &&
        genericCompatible H (shapeAllows s) a 0) = true := by
      simpa only [Bool.true_or,Bool.and_true] using af
    have may : shapeAllows s a = true := by
      have q := (Bool.and_eq_true_iff.mp hg).2
      unfold genericCompatible at q
      have z := List.all_eq_true.mp q 0 (List.mem_cons_self ..)
      simpa only [Nat.or_zero] using z
    apply List.contains_iff_mem.mpr
    refine List.mem_flatten.mpr ⟨[a],?_,by simp⟩
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨aR,by rw [may,Bool.and_true]; exact (Bool.and_eq_true_iff.mp hg).1⟩,rfl⟩
  · apply List.all_eq_true.mpr
    intro G hG
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hG
    simp [genericSeparated]

theorem shapeWin_sound {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (E : OmissionShapeEncoding F U) (H : List ℕ) (q : ℕ)
    (known : H.toFinset ⊆ F.image E.f) (proof : shapeWin E.shape H q) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card :=
  profileCertificate_sound F U E.f hsub hu hmin E.bound E.rank E.surj E.join E.inj H
     (shapeAllows E.shape) true q _ E.allowed (by simp) known (shapeWin_certificate _ _ _ proof)

theorem shapeStock_mem {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding F U) (hsub : ∀ A ∈ F, A ⊆ U)
    (A : Finset V) (aF : A ∈ F) (r : ℕ) (ar : A.card = r) :
    E.f A ∈ shapeStock E.shape r :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (E.bound A),
    by simp [E.rank A (hsub A aF),ar,E.allowed A aF]⟩

structure ShapePay (s : OmissionShape) (H : List ℕ) where
  q : ℕ
  proof : shapeWin s H q

structure ShapePairPay (s : OmissionShape) (a b : ℕ) where
  q : ℕ
  proof : shapeWin s (a::b::shapeHigh s) q

/-- The residual score check for a fixed pair can use one sextic and a
pentic, both already known to occur in the actual counterexample region. -/
inductive ShapePairBoard (s : OmissionShape) (a b : ℕ) where
  | direct (w : ShapePay s (a::b::shapeHigh s))
  | withSix (route : ∀ c ∈ shapeStock s 6,
      Nonempty (ShapePay s (c::a::b::shapeHigh s)) ∨
      ∀ d ∈ shapeStock s 5, Nonempty (ShapePay s (d::c::a::b::shapeHigh s)))

inductive ShapeCaseBoard (s : OmissionShape) where
  | direct (w : ShapePay s (shapeHigh s))
  | noSix (h : shapeStock s 6 = [])
  | noFive (h : shapeStock s 5 = [])
  | pair (route : ∀ a ∈ shapeStock s 7, ∀ b ∈ shapeStock s 7, a<b → Nonempty (ShapePairBoard s a b))

instance (s : OmissionShape) (L : List ℕ) : Decidable (∃ q ∈ List.range 512, shapeWin s L q) := inferInstance

theorem solve_shapeCaseBoard {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (E : OmissionShapeEncoding F U) (C : ShapeCaseBoard E.shape)
    (he : 2 ≤ (F.filter (fun A => A.card = 7)).card)
    (S P : Finset V) (sF : S ∈ F) (s6 : S.card = 6) (pF : P ∈ F) (p5 : P.card = 5) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  cases C with
  | direct w =>
    exact shapeWin_sound F U hsub hu hmin E _ w.q E.known w.proof
  | noSix h =>
    have e := shapeStock_mem E hsub S sF 6 s6
    rw [h] at e
    simp at e
  | noFive h =>
    have e := shapeStock_mem E hsub P pF 5 p5
    rw [h] at e
    simp at e
  | pair tab =>
    have prep (a b : Finset V) (aF : a ∈ F) (bF : b ∈ F)
        (a7 : a.card = 7) (b7 : b.card = 7) (lo : E.f a < E.f b) :
        ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
          ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
      let A := E.f a
      let B := E.f b
      have add (x : Finset V) (xF : x ∈ F) (L : List ℕ)
          (h : L.toFinset ⊆ F.image E.f) : (E.f x :: L).toFinset ⊆ F.image E.f := by
        intro a ha
        rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl|ha
        · exact mem_image_of_mem _ xF
        · exact h (List.mem_toFinset.mpr ha)
      have J : (A::B::shapeHigh E.shape).toFinset ⊆ F.image E.f :=
        add a aF _ (add b bF _ E.known)
      obtain ⟨D⟩ := tab A (shapeStock_mem E hsub a aF 7 a7) B (shapeStock_mem E hsub b bF 7 b7) lo
      cases D with
      | direct w => exact shapeWin_sound F U hsub hu hmin E _ w.q J w.proof
      | withSix g =>
        have K : (E.f S::A::B::shapeHigh E.shape).toFinset ⊆ F.image E.f := add S sF _ J
        rcases g (E.f S) (shapeStock_mem E hsub S sF 6 s6) with hs|d
        · obtain ⟨w⟩ := hs
          exact shapeWin_sound F U hsub hu hmin E _ w.q K w.proof
        · obtain ⟨w⟩ := d (E.f P) (shapeStock_mem E hsub P pF 5 p5)
          exact shapeWin_sound F U hsub hu hmin E _ w.q (add P pF _ K) w.proof
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (by omega : 1 < (F.filter (fun A => A.card = 7)).card)
    obtain ⟨aF,a7⟩ := mem_filter.mp ha
    obtain ⟨bF,b7⟩ := mem_filter.mp hb
    have e : E.f a ≠ E.f b := fun z => ne (E.inj a (hsub _ aF) b (hsub _ bF) z)
    rcases (show E.f a < E.f b ∨ E.f b < E.f a by omega) with h|h
    · exact prep a b aF bF a7 b7 h
    · exact prep b a bF aF b7 a7 h

#print axioms shapeWin_sound
#print axioms solve_shapeCaseBoard
end UnionClosedBoundary.NineMask
