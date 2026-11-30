import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
variable {n : ℕ}

/-- Two independent assignment flags per possible set index. -/
def orbitAssignmentKey (q : ℕ × Bool) : ℕ := 2*q.1 + if q.2 then 1 else 0

private theorem orbitAssignmentKey_inj : Function.Injective orbitAssignmentKey := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  cases x <;> cases y <;> simp [orbitAssignmentKey] at h ⊢ <;> omega

/-- Exact set encoding of fixed assignments. This uses structural
recursion, so the closed check also reduces inside the Lean kernel. -/
def orbitAssignmentBits : List (ℕ×Bool) → ℕ
  | [] => 0
  | q::S => 2^orbitAssignmentKey q ||| orbitAssignmentBits S

private theorem orbitAssignmentBits_mem (S : List (ℕ×Bool)) (a : ℕ×Bool) :
    (orbitAssignmentBits S).testBit (orbitAssignmentKey a) = true ↔ a ∈ S := by
  induction S with
  | nil => simp [orbitAssignmentBits]
  | cons q S ih =>
    simp only [orbitAssignmentBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · exact fun h => h.imp (fun e => (orbitAssignmentKey_inj e).symm) id
    · exact fun h => h.imp (fun e => congrArg orbitAssignmentKey e.symm) id

/-- Context invariance is checked by comparing exact assignment keys. -/
def orbitChoiceSorted (s : OmissionShape) (S : List (ℕ×Bool)) (a : ℕ)
    (q : ℕ × MaskRewire n) : Prop :=
  q.1 < 2^n ∧ rewireMask q.2 q.1 = a ∧ shapeOrbitValid s q.2 ∧
  (∀ b∈S, b.1<2^n) ∧
    orbitAssignmentBits (S.map (fixedRelabel q.2)) = orbitAssignmentBits S

instance (s : OmissionShape) (S : List (ℕ×Bool)) (a : ℕ)
    (q : ℕ × MaskRewire n) : Decidable (orbitChoiceSorted s S a q) := by
  unfold orbitChoiceSorted
  infer_instance

theorem orbitChoiceValid_of_sorted (s : OmissionShape) (S : List (ℕ×Bool))
    (a : ℕ) (q : ℕ × MaskRewire n) (h : orbitChoiceSorted s S a q) :
    orbitChoiceValid s S a q := by
  classical
  obtain ⟨lim,rel,shape,keys,eq⟩ := h
  refine ⟨lim,rel,shape,keys,?_⟩
  ext b
  simp only [List.mem_toFinset]
  rw [← orbitAssignmentBits_mem _ b, eq, orbitAssignmentBits_mem]

#print axioms orbitChoiceValid_of_sorted
end UnionClosedBoundary.FiniteMask
