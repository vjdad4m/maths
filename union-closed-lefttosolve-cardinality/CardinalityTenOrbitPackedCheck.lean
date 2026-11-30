import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

def orbitFixedKey (b : ℕ×Bool) := 2*b.1 + b.2.toNat

private theorem orbitFixedKey_injective : Function.Injective orbitFixedKey := by
  rintro ⟨a,v⟩ ⟨b,w⟩ e
  cases v <;> cases w <;> simp [orbitFixedKey, Bool.toNat] at e ⊢ <;> omega

def orbitFixedPacked : List (ℕ×Bool) → ℕ
  | [] => 0
  | b::S => (2 ^ orbitFixedKey b) ||| orbitFixedPacked S

theorem orbitFixedPacked_spec (S : List (ℕ×Bool)) (a : ℕ×Bool) :
    (orbitFixedPacked S).testBit (orbitFixedKey a) = true ↔ a∈S := by
  induction S with
  | nil => simp [orbitFixedPacked]
  | cons b S h =>
    simp only [orbitFixedPacked, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      h, List.mem_cons]
    constructor
    · rintro (e|e)
      · exact Or.inl (orbitFixedKey_injective (of_decide_eq_true e)).symm
      · exact Or.inr e
    · rintro (rfl|e)
      · exact Or.inl (decide_eq_true rfl)
      · exact Or.inr e

theorem orbitFixedPacked_eq_toFinset {S T : List (ℕ×Bool)}
    (eq : orbitFixedPacked S = orbitFixedPacked T) : S.toFinset=T.toFinset := by
  ext a
  rw [List.mem_toFinset,List.mem_toFinset,← orbitFixedPacked_spec,← orbitFixedPacked_spec,eq]

def orbitChoiceFast {n : ℕ} (s : OmissionShape) (S : List (ℕ×Bool))
    (a : ℕ) (q : ℕ × MaskRewire n) : Prop :=
  q.1<2^n ∧ rewireMask q.2 q.1 = a ∧ shapeOrbitValid s q.2 ∧
  orbitFixedPacked (S.map (fixedRelabel q.2)) = orbitFixedPacked S

instance {n : ℕ} (s : OmissionShape) (S : List (ℕ×Bool)) (a : ℕ) (q : ℕ × MaskRewire n) :
    Decidable (orbitChoiceFast s S a q) := by unfold orbitChoiceFast; infer_instance

theorem orbitChoiceFast_sound {n : ℕ} (s : OmissionShape) (S : List (ℕ×Bool))
    (a : ℕ) (q : ℕ × MaskRewire n) (bound : ∀ b∈S, b.1<2^n)
    (fast : orbitChoiceFast s S a q) : orbitChoiceValid s S a q :=
  ⟨fast.1,fast.2.1,fast.2.2.1,bound,orbitFixedPacked_eq_toFinset fast.2.2.2⟩

#print axioms orbitChoiceFast_sound
end UnionClosedBoundary.FiniteMask
