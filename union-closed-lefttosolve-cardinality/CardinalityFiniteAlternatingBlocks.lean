import CardinalityFiniteInterval
import CardinalityNineAlternatingBlocks

namespace UnionClosedBoundary
open FiniteMask Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 750000 in
/-- Pack any sequence of disjoint core/leaf blocks in alternating slots. -/
theorem encode_finite_alternating_blocks
    {n k : ℕ} (U : Finset V) (hU : U.card = n)
    (A B : Fin k → Finset V) (c l : ℕ → ℕ)
    (cSz : ∀ i : Fin k, c i.val = (A i).card) (lSz : ∀ i : Fin k, l i.val = (B i).card)
    (aSub : ∀ i, A i ⊆ U) (bSub : ∀ i, B i ⊆ U)
    (aa : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (bb : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ab : ∀ i j, Disjoint (A i) (B j)) :
    let start := blockPrefix (fun j => c j + l j)
    start k ≤ n ∧ ∃ f : Finset V → ℕ,
      (∀ P, f P < 2^n) ∧ (∀ P ⊆ U, (decode n (f P)).card = P.card) ∧
      (∀ x < 2^n, ∃ P ⊆ U, f P = x) ∧
      (∀ P Q, f (P ∪ Q) = f P ||| f Q) ∧
      (∀ P ⊆ U, ∀ Q ⊆ U, f P = f Q → P = Q) ∧
      (∀ P Q, f (P ∩ Q) = f P &&& f Q) ∧
      (∀ i : Fin k, f (A i) = (full (c i.val)) <<< start i.val) ∧
      (∀ i : Fin k, f (B i) = (full (l i.val)) <<< (start i.val+c i.val)) := by
  classical
  let J (i : Fin (2*k)) : Fin k := ⟨i.val/2,by have := i.isLt; omega⟩
  let G (i : Fin (2*k)) := if i.val%2=0 then A (J i) else B (J i)
  have sub (i : Fin (2*k)) : G i ⊆ U := by unfold G; split; exact aSub _; exact bSub _
  have sz (i : Fin (2*k)) : alternSizes c l i.val = (G i).card := by
    unfold alternSizes G
    split <;> first | exact cSz (J i) | exact lSz (J i)
  have dis (i j : Fin (2*k)) (ij : i≠j) : Disjoint (G i) (G j) := by
    have q : i.val ≠ j.val := fun e => ij (Fin.ext e)
    have d (h : i.val%2=j.val%2) : J i ≠ J j := by
      intro e
      have v : i.val/2=j.val/2 := congrArg Fin.val e
      omega
    unfold G
    split <;> rename_i h
    · split <;> rename_i u
      · exact aa _ _ (d (h.trans u.symm))
      · exact ab _ _
    · split <;> rename_i u
      · exact (ab _ _).symm
      · exact bb _ _ (d (by omega))
  obtain ⟨cap,f,lim,rank,sur,j,inj,inter,packed⟩ :=
    encode_finite_interval_blocks U hU G (alternSizes c l) sub dis sz
  rw [alternPrefix] at cap
  refine ⟨cap,f,lim,rank,sur,j,inj,inter,?_,?_⟩
  · intro i
    let u : Fin (2*k) := ⟨2*i.val,by have := i.isLt; omega⟩
    have h := packed u
    have q : G u = A i := by
      unfold G
      have kk : u.val % 2 = 0 := by dsimp [u]; omega
      rw [if_pos kk]
      congr 1
      apply Fin.ext
      dsimp [J,u]
      omega
    rw [q] at h
    change f (A i) = code (finiteInterval n (blockPrefix (alternSizes c l) (2*i.val))
      (alternSizes c l (2*i.val))) at h
    rw [alternPrefix,alternSizes_even] at h
    let start := blockPrefix (fun j => c j+l j)
    have ca : start i.val+c i.val ≤ n := by
      have w := blockPrefix_mono (fun j => c j+l j) (by have := i.isLt; omega : i.val+1≤k)
      rw [blockPrefix_succ] at w
      change start i.val + (c i.val+l i.val) ≤ start k at w
      change start k ≤ n at cap
      omega
    exact h.trans (finiteInterval_code n (start i.val) (c i.val) ca)
  · intro i
    let u : Fin (2*k) := ⟨2*i.val+1,by have := i.isLt; omega⟩
    have h := packed u
    have q : G u = B i := by
      unfold G
      have kk : ¬u.val%2=0 := by dsimp [u]; omega
      rw [if_neg kk]
      congr 1
      apply Fin.ext
      dsimp [J,u]
      omega
    rw [q] at h
    change f (B i) = code (finiteInterval n (blockPrefix (alternSizes c l) (2*i.val+1))
      (alternSizes c l (2*i.val+1))) at h
    rw [blockPrefix_succ,alternPrefix,alternSizes_odd,alternSizes_even] at h
    let start := blockPrefix (fun j => c j+l j)
    have ca : start i.val+c i.val+l i.val ≤ n := by
      have w := blockPrefix_mono (fun j => c j+l j) (by have := i.isLt; omega : i.val+1≤k)
      rw [blockPrefix_succ] at w
      change start i.val + (c i.val+l i.val) ≤ start k at w
      change start k ≤ n at cap
      omega
    exact h.trans (finiteInterval_code n (start i.val+c i.val) (l i.val) ca)

#print axioms encode_finite_alternating_blocks
end UnionClosedBoundary
