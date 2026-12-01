import CardinalityRegularFourteenCertificate

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def popIn (k a : ℕ) : ℕ :=
  ((univ : Finset (Fin 7)).filter (fun i => i.val < k ∧ a.testBit i.val)).card

def popOut (k a : ℕ) : ℕ :=
  ((univ : Finset (Fin 7)).filter (fun i => k ≤ i.val ∧ a.testBit i.val)).card

def encodeSubset7 (A : Finset (Fin 7)) : ℕ :=
  ∑ i ∈ A, 2 ^ i.val

def maskPerm7 (p : Equiv.Perm (Fin 7)) (a : ℕ) : ℕ :=
  encodeSubset7 ((decodeSubset 7 a).map p.toEmbedding)

private theorem encodeSubset7_decode_range :
    ∀ a ∈ range 128, encodeSubset7 (decodeSubset 7 a) = a := by decide

theorem encodeSubset7_decodeSubset (a : ℕ) (ha : a < 128) :
    encodeSubset7 (decodeSubset 7 a) = a :=
  encodeSubset7_decode_range a (mem_range.mpr ha)

theorem decodeSubset_encodeSubset7 (A : Finset (Fin 7)) :
    decodeSubset 7 (encodeSubset7 A) = A := by
  have hcov : A ∈ (range (2 ^ 7)).image (decodeSubset 7) := by
    rw [decodeSubset_covers]
    exact mem_powerset.mpr (subset_univ _)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hcov
  rw [encodeSubset7_decodeSubset a (by simpa using mem_range.mp ha)]

theorem encodeSubset7_lt (A : Finset (Fin 7)) : encodeSubset7 A < 128 := by
  have hcov : A ∈ (range (2 ^ 7)).image (decodeSubset 7) := by
    rw [decodeSubset_covers]
    exact mem_powerset.mpr (subset_univ _)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hcov
  rw [encodeSubset7_decodeSubset a (by simpa using mem_range.mp ha)]
  simpa using mem_range.mp ha

private theorem testBit_encodeSubset7 (A : Finset (Fin 7)) (i : Fin 7) :
    (encodeSubset7 A).testBit i.val = decide (i ∈ A) := by
  have h : i ∈ decodeSubset 7 (encodeSubset7 A) ↔ i ∈ A := by rw [decodeSubset_encodeSubset7]
  simp only [decodeSubset, mem_filter, mem_univ, true_and] at h
  cases hb : (encodeSubset7 A).testBit i.val <;> simp_all

theorem maskPerm7_lt (p : Equiv.Perm (Fin 7)) (a : ℕ) : maskPerm7 p a < 128 :=
  encodeSubset7_lt _

theorem decodeSubset_maskPerm7 (p : Equiv.Perm (Fin 7)) (a : ℕ) :
    decodeSubset 7 (maskPerm7 p a) = (decodeSubset 7 a).map p.toEmbedding :=
  decodeSubset_encodeSubset7 _

theorem testBit_maskPerm7 (p : Equiv.Perm (Fin 7)) (a : ℕ) (i : Fin 7) :
    (maskPerm7 p a).testBit i.val = a.testBit (p.symm i).val := by
  unfold maskPerm7
  rw [testBit_encodeSubset7]
  have hmem : i ∈ (decodeSubset 7 a).map p.toEmbedding ↔ a.testBit (p.symm i).val = true := by
    constructor
    · intro h
      obtain ⟨j, hj, hjp⟩ := mem_map.mp h
      have : p.symm i = j := by rw [← hjp]; exact p.symm_apply_apply j
      have hj' : p.symm i ∈ decodeSubset 7 a := this ▸ hj
      simpa [decodeSubset] using hj'
    · intro h
      exact mem_map.mpr ⟨p.symm i, by simpa [decodeSubset] using h, p.apply_symm_apply i⟩
  cases hb : a.testBit (p.symm i).val
  · simp [decodeSubset, hb]
  · simp [decodeSubset, hb]

theorem pop7_maskPerm7 (p : Equiv.Perm (Fin 7)) (a : ℕ) (ha : a < 128) :
    pop7 (maskPerm7 p a) = pop7 a := by
  rw [pop7_eq_card _ (mem_range.mpr (maskPerm7_lt p a)),
      pop7_eq_card _ (mem_range.mpr ha),
      decodeSubset_maskPerm7, card_map]

theorem maskPerm7_injOn (p : Equiv.Perm (Fin 7)) :
    Set.InjOn (maskPerm7 p) (range 128 : Set ℕ) := by
  intro a ha b hb h
  have hdec : (decodeSubset 7 a).map p.toEmbedding = (decodeSubset 7 b).map p.toEmbedding := by
    rw [← decodeSubset_maskPerm7, ← decodeSubset_maskPerm7, h]
  exact decodeSubset_inj_below 7 (mem_range.mp ha) (mem_range.mp hb) (map_injective _ hdec)

theorem popIn_maskPerm7 (k : ℕ) (p : Equiv.Perm (Fin 7))
    (hp : ∀ i : Fin 7, (p i).val < k ↔ i.val < k) (a : ℕ) :
    popIn k (maskPerm7 p a) = popIn k a := by
  unfold popIn
  have heq : (univ : Finset (Fin 7)).filter (fun i => i.val < k ∧ (maskPerm7 p a).testBit i.val) =
      ((univ : Finset (Fin 7)).filter (fun j => j.val < k ∧ a.testBit j.val)).map p.toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro ⟨hi, hbit⟩
      refine ⟨p.symm i, ⟨?_, ?_⟩, p.apply_symm_apply i⟩
      · exact (hp (p.symm i)).mp (by simpa using hi)
      · rwa [testBit_maskPerm7] at hbit
    · rintro ⟨j, ⟨hj, hbit⟩, rfl⟩
      refine ⟨(hp j).mpr hj, ?_⟩
      rw [testBit_maskPerm7, p.symm_apply_apply]
      exact hbit
  rw [heq, card_map]

theorem popOut_maskPerm7 (k : ℕ) (p : Equiv.Perm (Fin 7))
    (hp : ∀ i : Fin 7, (p i).val < k ↔ i.val < k) (a : ℕ) :
    popOut k (maskPerm7 p a) = popOut k a := by
  unfold popOut
  have hp' : ∀ i : Fin 7, k ≤ (p i).val ↔ k ≤ i.val := by
    intro i; have := hp i; omega
  have heq : (univ : Finset (Fin 7)).filter (fun i => k ≤ i.val ∧ (maskPerm7 p a).testBit i.val) =
      ((univ : Finset (Fin 7)).filter (fun j => k ≤ j.val ∧ a.testBit j.val)).map p.toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro ⟨hi, hbit⟩
      refine ⟨p.symm i, ⟨?_, ?_⟩, p.apply_symm_apply i⟩
      · exact (hp' (p.symm i)).mp (by simpa using hi)
      · rwa [testBit_maskPerm7] at hbit
    · rintro ⟨j, ⟨hj, hbit⟩, rfl⟩
      refine ⟨(hp' j).mpr hj, ?_⟩
      rw [testBit_maskPerm7, p.symm_apply_apply]
      exact hbit
  rw [heq, card_map]

theorem exists_block_perm (k a b : ℕ) (_ha : a < 128) (hb : b < 128)
    (hIn : popIn k a = popIn k b) (hOut : popOut k a = popOut k b) :
    ∃ p : Equiv.Perm (Fin 7),
      (∀ i : Fin 7, (p i).val < k ↔ i.val < k) ∧ maskPerm7 p a = b := by
  classical
  let A1 := (univ : Finset (Fin 7)).filter (fun i => i.val < k ∧ a.testBit i.val)
  let A2 := (univ : Finset (Fin 7)).filter (fun i => i.val < k ∧ !a.testBit i.val)
  let A3 := (univ : Finset (Fin 7)).filter (fun i => k ≤ i.val ∧ a.testBit i.val)
  let A4 := (univ : Finset (Fin 7)).filter (fun i => k ≤ i.val ∧ !a.testBit i.val)
  let B1 := (univ : Finset (Fin 7)).filter (fun i => i.val < k ∧ b.testBit i.val)
  let B2 := (univ : Finset (Fin 7)).filter (fun i => i.val < k ∧ !b.testBit i.val)
  let B3 := (univ : Finset (Fin 7)).filter (fun i => k ≤ i.val ∧ b.testBit i.val)
  let B4 := (univ : Finset (Fin 7)).filter (fun i => k ≤ i.val ∧ !b.testBit i.val)
  have c1 : A1.card = B1.card := hIn
  have c3 : A3.card = B3.card := hOut
  have hA12 : A1.card + A2.card = ((univ : Finset (Fin 7)).filter (fun i => i.val < k)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [A1, A2, mem_union, mem_filter, mem_univ, true_and]
      cases a.testBit i.val <;> simp
    · exact disjoint_left.mpr (fun i h1 h2 => by
        simp only [A1, A2, mem_filter] at h1 h2; rw [h1.2.2] at h2; simp at h2)
  have hB12 : B1.card + B2.card = ((univ : Finset (Fin 7)).filter (fun i => i.val < k)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [B1, B2, mem_union, mem_filter, mem_univ, true_and]
      cases b.testBit i.val <;> simp
    · exact disjoint_left.mpr (fun i h1 h2 => by
        simp only [B1, B2, mem_filter] at h1 h2; rw [h1.2.2] at h2; simp at h2)
  have hA34 : A3.card + A4.card = ((univ : Finset (Fin 7)).filter (fun i => k ≤ i.val)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [A3, A4, mem_union, mem_filter, mem_univ, true_and]
      cases a.testBit i.val <;> simp
    · exact disjoint_left.mpr (fun i h1 h2 => by
        simp only [A3, A4, mem_filter] at h1 h2; rw [h1.2.2] at h2; simp at h2)
  have hB34 : B3.card + B4.card = ((univ : Finset (Fin 7)).filter (fun i => k ≤ i.val)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [B3, B4, mem_union, mem_filter, mem_univ, true_and]
      cases b.testBit i.val <;> simp
    · exact disjoint_left.mpr (fun i h1 h2 => by
        simp only [B3, B4, mem_filter] at h1 h2; rw [h1.2.2] at h2; simp at h2)
  have c2 : A2.card = B2.card := by omega
  have c4 : A4.card = B4.card := by omega
  let e1 : ↥A1 ≃ ↥B1 := Fintype.equivOfCardEq (by simpa using c1)
  let e2 : ↥A2 ≃ ↥B2 := Fintype.equivOfCardEq (by simpa using c2)
  let e3 : ↥A3 ≃ ↥B3 := Fintype.equivOfCardEq (by simpa using c3)
  let e4 : ↥A4 ≃ ↥B4 := Fintype.equivOfCardEq (by simpa using c4)
  let toF (i : Fin 7) : Fin 7 :=
    if h1 : i.val < k then
      if h2 : a.testBit i.val = true then (e1 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).val
      else (e2 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).val
    else
      if h2 : a.testBit i.val = true then (e3 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).val
      else (e4 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val
  let invF (j : Fin 7) : Fin 7 :=
    if h1 : j.val < k then
      if h2 : b.testBit j.val = true then (e1.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).val
      else (e2.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).val
    else
      if h2 : b.testBit j.val = true then (e3.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).val
      else (e4.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val
  have hleft : Function.LeftInverse invF toF := by
    intro i
    by_cases h1 : i.val < k <;> by_cases h2 : a.testBit i.val = true
    · have hto : toF i = (e1 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).val := by simp [toF, h1, h2]
      have hp := (e1 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).property
      simp only [B1, mem_filter, mem_univ, true_and] at hp
      rw [hto]; simp only [invF, hp.1, hp.2, dite_true]
      exact congrArg Subtype.val (e1.symm_apply_apply _)
    · have hto : toF i = (e2 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).val := by simp [toF, h1, h2]
      have hp := (e2 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).property
      simp only [B2, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hp
      have hnb : ¬ b.testBit (e2 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).val = true := by
        simp [hp.2]
      rw [hto]; simp only [invF, hp.1, hnb, dite_true]
      exact congrArg Subtype.val (e2.symm_apply_apply _)
    · have hto : toF i = (e3 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).val := by simp [toF, h1, h2]
      have hp := (e3 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).property
      simp only [B3, mem_filter, mem_univ, true_and] at hp
      have hnl : ¬ (e3 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).val.val < k := by omega
      rw [hto]; simp only [invF, hnl, hp.2, dite_true, dite_false]
      exact congrArg Subtype.val (e3.symm_apply_apply _)
    · have hto : toF i = (e4 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val := by simp [toF, h1, h2]
      have hp := (e4 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).property
      simp only [B4, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hp
      have hnl : ¬ (e4 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val.val < k := by omega
      have hnb : ¬ b.testBit (e4 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val = true := by
        simp [hp.2]
      rw [hto]; simp only [invF, hnl, hnb, dite_false]
      exact congrArg Subtype.val (e4.symm_apply_apply _)
  have hright : Function.RightInverse invF toF := by
    intro j
    by_cases h1 : j.val < k <;> by_cases h2 : b.testBit j.val = true
    · have hinv : invF j = (e1.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).val := by simp [invF, h1, h2]
      have hp := (e1.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).property
      simp only [A1, mem_filter, mem_univ, true_and] at hp
      rw [hinv]; simp only [toF, hp.1, hp.2, dite_true]
      exact congrArg Subtype.val (e1.apply_symm_apply _)
    · have hinv : invF j = (e2.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).val := by simp [invF, h1, h2]
      have hp := (e2.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).property
      simp only [A2, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hp
      have hna : ¬ a.testBit (e2.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).val = true := by
        simp [hp.2]
      rw [hinv]; simp only [toF, hp.1, hna, dite_true]
      exact congrArg Subtype.val (e2.apply_symm_apply _)
    · have hinv : invF j = (e3.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).val := by simp [invF, h1, h2]
      have hp := (e3.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).property
      simp only [A3, mem_filter, mem_univ, true_and] at hp
      have hnl : ¬ (e3.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).val.val < k := by omega
      rw [hinv]; simp only [toF, hnl, hp.2, dite_true, dite_false]
      exact congrArg Subtype.val (e3.apply_symm_apply _)
    · have hinv : invF j = (e4.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val := by simp [invF, h1, h2]
      have hp := (e4.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).property
      simp only [A4, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hp
      have hnl : ¬ (e4.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val.val < k := by omega
      have hna : ¬ a.testBit (e4.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).val = true := by
        simp [hp.2]
      rw [hinv]; simp only [toF, hnl, hna, dite_false]
      exact congrArg Subtype.val (e4.apply_symm_apply _)
  let p : Equiv.Perm (Fin 7) := ⟨toF, invF, hleft, hright⟩
  refine ⟨p, ?_, ?_⟩
  · intro i
    change (toF i).val < k ↔ i.val < k
    by_cases h1 : i.val < k <;> by_cases h2 : a.testBit i.val = true
    · have hp := (e1 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).property
      simp only [B1, mem_filter, mem_univ, true_and] at hp
      simp [toF, h1, h2, hp.1]
    · have hp := (e2 ⟨i, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).property
      simp only [B2, mem_filter, mem_univ, true_and] at hp
      simp [toF, h1, h2, hp.1]
    · have hp := (e3 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).property
      simp only [B3, mem_filter, mem_univ, true_and] at hp
      simp [toF, h1, h2]; omega
    · have hp := (e4 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).property
      simp only [B4, mem_filter, mem_univ, true_and] at hp
      simp [toF, h1, h2]; omega
  · apply decodeSubset_inj_below 7 (maskPerm7_lt p a) hb
    ext j
    simp only [decodeSubset, mem_filter, mem_univ, true_and, testBit_maskPerm7]
    change a.testBit (invF j).val = true ↔ b.testBit j.val = true
    by_cases h1 : j.val < k <;> by_cases h2 : b.testBit j.val = true
    · have hp := (e1.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).property
      simp only [A1, mem_filter, mem_univ, true_and] at hp
      simp [invF, h1, h2, hp.2]
    · have hp := (e2.symm ⟨j, mem_filter.mpr ⟨mem_univ _, h1, by simp [h2]⟩⟩).property
      simp only [A2, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hp
      simp [invF, h1, h2, hp.2]
    · have hp := (e3.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, h2⟩⟩).property
      simp only [A3, mem_filter, mem_univ, true_and] at hp
      simp [invF, h1, h2, hp.2]
    · have hp := (e4.symm ⟨j, mem_filter.mpr ⟨mem_univ _, by omega, by simp [h2]⟩⟩).property
      simp only [A4, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hp
      simp [invF, h1, h2, hp.2]

theorem orbit_closed_of_spec (k : ℕ) (O : Finset ℕ) (q1 q2 : ℕ)
    (heq : O = (range 128).filter (fun x => popIn k x = q1 ∧ popOut k x = q2)) :
    ∀ p : Equiv.Perm (Fin 7), (∀ i : Fin 7, (p i).val < k ↔ i.val < k) →
      ∀ x ∈ range 128, maskPerm7 p x ∈ O → x ∈ O := by
  intro p hp x hx hm
  rw [heq] at hm ⊢
  obtain ⟨_, h1, h2⟩ := mem_filter.mp hm
  rw [popIn_maskPerm7 k p hp x] at h1
  rw [popOut_maskPerm7 k p hp x] at h2
  exact mem_filter.mpr ⟨hx, h1, h2⟩

theorem disjoint_image_maskPerm7_of_orbit (k : ℕ) (p : Equiv.Perm (Fin 7))
    (hp : ∀ i : Fin 7, (p i).val < k ↔ i.val < k)
    (O S : Finset ℕ) (sub : S ⊆ range 128)
    (hclosed : ∀ p : Equiv.Perm (Fin 7), (∀ i : Fin 7, (p i).val < k ↔ i.val < k) →
      ∀ x ∈ range 128, maskPerm7 p x ∈ O → x ∈ O)
    (hdisj : Disjoint O S) :
    Disjoint O (S.image (maskPerm7 p)) := by
  refine disjoint_left.mpr ?_
  intro y hyO hyImg
  obtain ⟨x, hxS, rfl⟩ := mem_image.mp hyImg
  exact disjoint_left.mp hdisj (hclosed p hp x (sub hxS) hyO) hxS

#print axioms exists_block_perm
#print axioms disjoint_image_maskPerm7_of_orbit
end UnionClosedBoundary
