import CardinalityFiniteLPStrong
import CardinalityTenLPDense

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def strongRowTouches {n : ℕ} (i : ℕ) : StrongLPRow n → Bool
  | .base r => lpRowTouches i r
  | .clique u C => u / 16 == i || C.any (fun a => a / 16 == i)

theorem strongCoeff_not_touched {n a i : ℕ} (r : StrongLPRow n)
    (ha : a/16=i) (h : strongRowTouches i r = false) : strongCoeff r a = 0 := by
  cases r with
  | base r => exact lpRowCoeff_eq_zero_of_not_touches r ha h
  | clique u C =>
    obtain ⟨h₁,h₂⟩ := Bool.or_eq_false_iff.mp h
    have nua : u≠a := fun e => by
      subst u
      simp [ha] at h₁
    have notC : a∉C := fun mem => by
      have h : C.any (fun z => z / 16 == i) = true := List.any_eq_true.mpr ⟨a,mem,by simp [ha]⟩
      rw [h] at h₂
      contradiction
    simp [strongCoeff, commonCliqueCoeff, indicator, nua, notC]

theorem strongCoeff_touched_filter {n a i : ℕ} (L : StrongLPCombo n) (ha : a/16=i) :
    strongComboCoeff (L.filter (fun p => strongRowTouches i p.2)) a =
      strongComboCoeff L a := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    cases h : strongRowTouches i p.2
    · have z := strongCoeff_not_touched p.2 ha h
      simpa [List.filter_cons,h,strongComboCoeff,z] using ih
    · simpa [List.filter_cons,h,strongComboCoeff] using
        congrArg (fun t : ℤ => (p.1:ℤ)*strongCoeff p.2 a+t) ih

def strongCachedChunk (mask : ℕ) (L : StrongLPCombo 10) (i : ℕ) : ℤ :=
  let kept := L.filter (fun p => strongRowTouches i p.2)
  ∑ j ∈ range 16,
    let a := 16*i+j
    if mask.testBit a then min 0 (strongComboCoeff kept a) else 0

theorem strongNetLower_chunks (s : OmissionShape) (L : StrongLPCombo 10)
    (mask : ℕ) (hm : LPSlotsChecked s mask) :
    strongNetLower s L = ∑ i ∈ range 64, strongCachedChunk mask L i := by
  classical
  let g (a : ℕ) : ℤ := if shapeLPSlot 10 s a then min 0 (strongComboCoeff L a) else 0
  have a : strongNetLower s L = ∑ x ∈ range 1024, g x := by
    unfold strongNetLower
    rw [sum_filter]
    rw [show (2:ℕ)^10 = 1024 by decide]
  rw [a]
  have e : (∑ x ∈ (range 64) ×ˢ (range 16), g (16*x.1+x.2)) =
      ∑ x ∈ range 1024, g x := by
    refine sum_bij (fun p _ => 16*p.1+p.2) ?_ ?_ ?_ (by simp)
    · rintro ⟨i,j⟩ h
      obtain ⟨a,b⟩ := mem_product.mp h
      have u := mem_range.mp a
      have v := mem_range.mp b
      exact mem_range.mpr (by omega)
    · rintro ⟨i,j⟩ hA ⟨k,l⟩ hB eq
      have a := mem_range.mp (mem_product.mp hA).2
      have b := mem_range.mp (mem_product.mp hB).2
      change 16*i+j=16*k+l at eq
      exact Prod.ext (by omega) (by omega)
    · intro j hj
      have h := mem_range.mp hj
      refine ⟨(j/16,j%16),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      omega
  rw [← e,sum_product]
  apply sum_congr rfl
  intro i ih
  unfold strongCachedChunk
  apply sum_congr rfl
  intro j jh
  have hi := mem_range.mp ih
  have hj := mem_range.mp jh
  have bd : 16*i+j < 1024 := by omega
  dsimp only [g]
  rw [show mask.testBit (16*i+j) = shapeLPSlot 10 s (16*i+j) from hm ⟨_,bd⟩]
  rw [strongCoeff_touched_filter L (i:=i) (by omega : (16*i+j)/16=i)]

theorem strongPass_from_cached_chunks (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : StrongLPCombo 10) (m : ℕ) (hm : LPSlotsChecked s m) (d : ℕ → ℤ)
    (legal : ∀ r∈L, strongLegal H S r.2)
    (all : ∀ i : Fin 64, strongCachedChunk m L i.val = d i.val)
    (positive : strongComboRhs L < ∑ i ∈ range 64, d i) :
    strongPass s H S L := by
  refine ⟨legal,?_⟩
  rw [strongNetLower_chunks s L m hm]
  have eq : (∑ i ∈ range 64, strongCachedChunk m L i) = ∑ i ∈ range 64,d i :=
    sum_congr rfl (fun i hi => all ⟨i,mem_range.mp hi⟩)
  rwa [eq]

#print axioms strongPass_from_cached_chunks
end UnionClosedBoundary.FiniteMask
