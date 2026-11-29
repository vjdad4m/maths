import CardinalitySevenConstraints

namespace UnionClosedBoundary.Search.Seven

open Finset

abbrev Family := Finset (Finset (Fin 7))

def transport (e : Equiv.Perm (Fin 7)) (F : Family) : Family :=
  F.map (Finset.mapEmbedding e.toEmbedding).toEmbedding

theorem mem_transport (e : Equiv.Perm (Fin 7)) (F : Family) (A : Finset (Fin 7)) :
    A.map e.toEmbedding ∈ transport e F ↔ A ∈ F := by
  change (Finset.mapEmbedding e.toEmbedding).toEmbedding A ∈ F.map _ ↔ A ∈ F
  simp

theorem score_transport (e : Equiv.Perm (Fin 7)) (F : Family) (k : Fin 7) :
    score (transport e F) (e k) = score F k := by
  unfold score transport
  rw [sum_map]
  apply sum_congr rfl
  intro A _
  simp [contribution]

structure Bad (F : Family) : Prop where
  top_mem : univ ∈ F
  empty_mem : ∅ ∈ F
  anchor_mem : ({0,1,2} : Finset (Fin 7)) ∈ F
  short : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card
  closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
  neg : ∀ k, score F k < 0

def anchor : Finset (Fin 7) := {0,1,2}

theorem bad_transport (F : Family) (h : Bad F) (e : Equiv.Perm (Fin 7))
    (he : anchor.map e.toEmbedding = anchor) : Bad (transport e F) := by
  constructor
  · have ht : (univ : Finset (Fin 7)).map e.toEmbedding = univ := by
      ext k
      simp
    rw [← ht, mem_transport]
    exact h.top_mem
  · simpa using (mem_transport e F ∅).2 h.empty_mem
  · change anchor ∈ _
    rw [← he,mem_transport]
    exact h.anchor_mem
  · intro A hA hn
    obtain ⟨B,hB,rfl⟩ := Finset.mem_map.mp hA
    change (B.map e.toEmbedding).Nonempty at hn
    change 3 ≤ (B.map e.toEmbedding).card
    simpa using h.short B hB (by simpa using hn)
  · intro A hA B hB
    obtain ⟨A',hA',rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B',hB',rfl⟩ := Finset.mem_map.mp hB
    change A'.map e.toEmbedding ∪ B'.map e.toEmbedding ∈ transport e F
    rw [← map_union,mem_transport]
    exact h.closed _ hA' _ hB'
  · intro k
    obtain ⟨j,rfl⟩ := e.surjective k
    rw [score_transport]
    exact h.neg _

theorem membership_transport (F : Family) (e : Equiv.Perm (Fin 7))
    (π : Mask → Mask) (hπ : ∀ m, (original (π m)).map e.toEmbedding = original m) :
    membership F ∘ π = membership (transport e F) := by
  funext m
  simp only [Function.comp_apply, membership]
  simp [← hπ m, mem_transport]

/-- The lex minimum need only range over genuine set-family counterexamples.
When each generated action is a relabeling of the fixed triple, this gives
all three parts of the exact model's validity simultaneously. -/
theorem exists_model_of_bad
    (relabeled : ∀ (i : Nat) (π : Mask → Mask), sys.actions[i]? = some π →
      ∃ e : Equiv.Perm (Fin 7), anchor.map e.toEmbedding = anchor ∧
        ∀ m, (original (π m)).map e.toEmbedding = original m)
    (hb : ∃ F, Bad F) :
    ∃ b, Agrees initialMask b ∧ Valid sys b := by
  classical
  obtain ⟨F,hF⟩ := hb
  let good (b : Mask → Bool) := ∃ G, Bad G ∧ membership G = b
  obtain ⟨b, ⟨G,hG,rfl⟩, hmin⟩ :=
    exists_lex_min sys.order good ⟨membership F, F, hF, rfl⟩
  refine ⟨membership G, membership_agrees G hG.top_mem hG.empty_mem hG.anchor_mem hG.short, ?_⟩
  refine ⟨membership_valid_horns G hG.closed, membership_valid_rows G hG.neg, ?_⟩
  intro i π hi
  obtain ⟨e,he,hm⟩ := relabeled i π hi
  apply hmin
  exact ⟨transport e G, bad_transport G hG e he, (membership_transport G e π hm).symm⟩

#print axioms score_transport
#print axioms bad_transport
#print axioms exists_model_of_bad

end UnionClosedBoundary.Search.Seven

namespace UnionClosedBoundary.Search.Seven

open Finset

/-- Pull a mask back along an explicit map of its coordinates. -/
def pullBits (f : Fin 7 → Fin 7) (m : Mask) : List (Fin 7) → Nat
  | [] => 0
  | k :: ks => (if m.val.testBit (f k).val then 2 ^ k.val else 0) ||| pullBits f m ks

theorem pullBits_lt (f : Fin 7 → Fin 7) (m : Mask) (ks : List (Fin 7)) :
    pullBits f m ks < 128 := by
  induction ks with
  | nil => change 0 < 128; decide
  | cons k ks ih =>
    apply Nat.or_lt_two_pow (n := 7) _ ih
    split
    · exact Nat.pow_lt_pow_right (by decide) k.isLt
    · decide

theorem pullBits_bit (f : Fin 7 → Fin 7) (m : Mask) (ks : List (Fin 7)) (j : Fin 7) :
    (pullBits f m ks).testBit j.val = (ks.contains j && m.val.testBit (f j).val) := by
  induction ks with
  | nil => simp [pullBits]
  | cons k ks ih =>
    rw [pullBits, Nat.testBit_or, ih]
    by_cases h : k = j
    · subst k
      cases m.val.testBit (f j).val <;> simp [ Nat.testBit_two_pow_self]
    · have hh : k.val ≠ j.val := fun eq => h (Fin.ext eq)
      cases m.val.testBit (f k).val <;>
        simp [Nat.testBit_two_pow_of_ne hh, Ne.symm h]

def pullMask (f : Fin 7 → Fin 7) (m : Mask) : Mask :=
  ⟨pullBits f m (List.finRange 7), pullBits_lt f m _⟩

theorem pullMask_bit (f : Fin 7 → Fin 7) (m : Mask) (j : Fin 7) :
    (pullMask f m).val.testBit j.val = m.val.testBit (f j).val := by
  have h : (List.finRange 7).contains j = true :=
    List.contains_iff_mem.mpr (List.mem_finRange j)
  change (pullBits f m (List.finRange 7)).testBit j.val = _
  rw [pullBits_bit, h]
  rfl

theorem original_pullMask (e : Equiv.Perm (Fin 7)) (m : Mask) :
    (original (pullMask e m)).map e.toEmbedding = original m := by
  ext k
  obtain ⟨j,rfl⟩ := e.surjective k
  simp [original, maskSet, pullMask_bit]

#print axioms original_pullMask

end UnionClosedBoundary.Search.Seven
