import CardinalityNineOneSexticBoard

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 14000 in
private theorem single_bit_code : ∀ a ∈ List.range 512, width a = 1 →
    a ∈ (List.range 9).map (fun i => 1 <<< i) := by decide +kernel

private theorem single_bit_info : ∀ i ∈ List.range 9,
    (1 <<< i : ℕ) < 512 ∧ width (1 <<< i) = 1 := by decide +kernel

namespace NineMask

def octicsAtMask (M : ℕ) : List ℕ :=
  ((List.range 9).filter fun i => M.testBit i).map octicMaskOf

theorem testBit_flag (i k : ℕ) : (1 <<< i : ℕ).testBit k = decide (i = k) := by
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem marker_bit_lookup (m i : ℕ) :
    m.testBit i = true ↔ (1 <<< i) &&& m = (1 <<< i) := by
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,testBit_flag]
    by_cases h : i = k
    · subst k
      simp [e]
    · simp [h]
  · intro e
    have h := congrArg (fun n : ℕ => n.testBit i) e
    simpa [Nat.testBit_and,testBit_flag] using h

end NineMask

theorem encoded_nine_complement
    (U S : Finset V) (f : Finset V → ℕ) (hS : S ⊆ U) (hU : f U = 511)
    (h0 : f ∅ = 0)
    (join : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inter : ∀ A B, f (A ∩ B) = f A &&& f B) :
    f (U \ S) = 511 ^^^ f S := by
  classical
  apply complement_mask_of_disjoint_or
  · rw [← join,union_comm,sdiff_union_of_subset hS,hU]
  · have h : S ∩ (U \ S) = ∅ := by ext z; simp
    rw [← inter,h,h0]

/-- The exact list of eight-sets after an encoding is determined by the
set of their omitted points, not by any other sets in the family. -/
theorem encode_octic_masks_arbitrary
    (F : Finset (Finset V)) (U X : Finset V) (enc : Finset V → ℕ)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U) (xsub : X ⊆ U)
    (hX : ∀ x, x ∈ X ↔ x ∈ U ∧ U.erase x ∈ F)
    (lim : ∀ A, enc A < 512) (rank : ∀ A ⊆ U, width (enc A) = A.card)
    (surj : ∀ a < 512, ∃ A ⊆ U, enc A = a)
    (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
    (inter : ∀ A B, enc (A ∩ B) = enc A &&& enc B) :
    ∀ a, a ∈ octicsAtMask (enc X) ↔ a ∈ (F.filter (fun A => A.card = 8)).image enc := by
  classical
  have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have e0 : enc (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
  have bar (S : Finset V) (hS : S ⊆ U) : enc (U \ S) = 511 ^^^ enc S :=
    encoded_nine_complement U S enc hS eU e0 join inter
  have er (x : V) : U.erase x = U \ {x} := by ext z; simp [and_comm]
  have xe (x : V) (hx : x ∈ U) (i : ℕ) (q : enc {x} = (1 <<< i)) :
      (enc X).testBit i = true ↔ x ∈ X := by
    rw [marker_bit_lookup,← q,← inter]
    constructor
    · intro he
      have d : ({x} : Finset V) ∩ X = {x} := inj _ (inter_subset_right.trans xsub)
        _ (singleton_subset_iff.mpr hx) he
      have hh : x ∈ ({x} : Finset V) ∩ X := d.symm ▸ mem_singleton_self _
      exact (mem_inter.mp hh).2
    · intro h
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)]
  intro a
  constructor
  · intro ha
    obtain ⟨i,hi,e⟩ := List.mem_map.mp ha
    obtain ⟨ir,hbit⟩ := List.mem_filter.mp hi
    obtain ⟨limi,r⟩ := single_bit_info i ir
    obtain ⟨P,hP,eP⟩ := surj _ limi
    have p1 : P.card = 1 := by rw [← rank _ hP,eP,r]
    obtain ⟨x,rfl⟩ := card_eq_one.mp p1
    have xu : x ∈ U := hP (mem_singleton_self _)
    have xf := (hX x).mp ((xe x xu i eP).mp hbit)
    have c : (U.erase x).card = 8 := by rw [card_erase_of_mem xu,hU]
    refine mem_image.mpr ⟨U.erase x,mem_filter.mpr ⟨xf.2,c⟩,?_⟩
    rw [er,bar _ hP,eP]
    exact e
  · intro hb
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
    obtain ⟨ha,a8⟩ := mem_filter.mp hA
    have au := hsub _ ha
    have cq := card_sdiff_of_subset au
    rw [hU,a8] at cq
    obtain ⟨x,hx⟩ := card_eq_one.mp cq
    have xu : x ∈ U := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).1
    have heq : U.erase x = A := by rw [er,← hx,Finset.sdiff_sdiff_eq_self au]
    have hxX := (hX x).mpr ⟨xu,heq.symm ▸ ha⟩
    have esub : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xu
    have h1 : width (enc ({x} : Finset V)) = 1 := by rw [rank _ esub,card_singleton]
    obtain ⟨i,hi,ei⟩ := List.mem_map.mp
      (single_bit_code (enc {x}) (List.mem_range.mpr (lim _)) h1)
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,?_⟩,?_⟩
    · exact (xe x xu i ei.symm).mpr hxX
    · rw [← heq,er,bar _ esub,← ei]
      rfl

theorem encode_marked_octic_masks
    (F : Finset (Finset V)) (U X : Finset V) (enc : Finset V → ℕ) (p j : ℕ)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U) (xsub : X ⊆ U)
    (_hp : p ≤ 6) (_hj : j ≤ 3) (eX : enc X = twoPartMark p j)
    (hX : ∀ x, x ∈ X ↔ x ∈ U ∧ U.erase x ∈ F)
    (lim : ∀ A, enc A < 512) (rank : ∀ A ⊆ U, width (enc A) = A.card)
    (surj : ∀ a < 512, ∃ A ⊆ U, enc A = a)
    (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
    (inter : ∀ A B, enc (A ∩ B) = enc A &&& enc B) :
    ∀ a, a ∈ markedOctics p j ↔ a ∈ (F.filter (fun A => A.card = 8)).image enc := by
  have h := encode_octic_masks_arbitrary F U X enc hU hsub xsub hX lim rank surj join inj inter
  rw [eX] at h
  exact h

#print axioms encode_octic_masks_arbitrary
#print axioms encode_marked_octic_masks
end UnionClosedBoundary
