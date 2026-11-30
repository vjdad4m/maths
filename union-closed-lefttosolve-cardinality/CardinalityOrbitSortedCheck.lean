import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
variable {n : ℕ}

/-- Two independent assignment flags per possible set index. -/
private def orbitAssignmentKey (q : ℕ × Bool) : ℕ := 2*q.1 + if q.2 then 1 else 0

private theorem orbitAssignmentKey_inj : Function.Injective orbitAssignmentKey := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  cases x <;> cases y <;> simp [orbitAssignmentKey] at h ⊢ <;> omega

private def orbitSort (S : List (ℕ×Bool)) : List ℕ :=
  (S.map orbitAssignmentKey).mergeSort

private theorem orbitSort_mem (S : List (ℕ×Bool)) (a : ℕ×Bool) :
    orbitAssignmentKey a ∈ orbitSort S ↔ a ∈ S := by
  unfold orbitSort
  have e : ((S.map orbitAssignmentKey).mergeSort).Perm (S.map orbitAssignmentKey) :=
    List.mergeSort_perm _ _
  rw [e.mem_iff]
  constructor
  · intro h
    obtain ⟨q, hm, e⟩ := List.mem_map.mp h
    exact orbitAssignmentKey_inj e ▸ hm
  · intro h
    exact List.mem_map.mpr ⟨a,h,rfl⟩

/-- Check fixed-context invariance by sorting scalar keys instead of
repeatedly searching both lists. Both checks assert the same membership
on contexts without relying on any external computation. -/
def orbitChoiceSorted (s : OmissionShape) (S : List (ℕ×Bool)) (a : ℕ)
    (q : ℕ × MaskRewire n) : Prop :=
  q.1 < 2^n ∧ rewireMask q.2 q.1 = a ∧ shapeOrbitValid s q.2 ∧
  (∀ b∈S, b.1<2^n) ∧ orbitSort (S.map (fixedRelabel q.2)) = orbitSort S

instance (s : OmissionShape) (S : List (ℕ×Bool)) (a : ℕ)
    (q : ℕ × MaskRewire n) : Decidable (orbitChoiceSorted s S a q) := by
  unfold orbitChoiceSorted
  infer_instance

theorem orbitChoiceValid_of_sorted (s : OmissionShape) (S : List (ℕ×Bool))
    (a : ℕ) (q : ℕ × MaskRewire n) (h : orbitChoiceSorted s S a q) :
    orbitChoiceValid s S a q := by
  classical
  obtain ⟨lim, rel, shape, keys, eq⟩ := h
  refine ⟨lim,rel,shape,keys,?_⟩
  ext b
  simp only [List.mem_toFinset]
  rw [← orbitSort_mem _ b, eq, orbitSort_mem]

#print axioms orbitChoiceValid_of_sorted
end UnionClosedBoundary.FiniteMask
