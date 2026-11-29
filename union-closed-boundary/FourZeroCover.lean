import FourZeroRelabel

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A counterexample to a trace certificate needs at most one row per
zero coordinate. This bounds the depth of an exhaustive search by four,
independently of the size of the compatible collection. -/
theorem traceCertificate_of_bounded (Z : Finset V)
    (checked : ∀ (A : Finset (Finset V)) (R : Finset (Finset (Finset V))),
      R.card ≤ Z.card →
      A ⊆ Z.powerset → ∅ ∈ A → InterClosed A →
      (∀ B ∈ R, B ⊆ Z.powerset ∧ InterClosed B ∧ A.card < B.card ∧ TraceCompatible A A B) →
      (∀ B ∈ R, ∀ D ∈ R, B ≠ D → TraceCompatible A B D) →
      ∃ k ∈ Z, ∀ B ∈ R, 0 ≤ traceScore k A + traceScore k B) :
    TraceCertificate Z := by
  classical
  intro A R ha hb hc hrows hp
  by_contra! fail
  have g (k : Z) : ∃ B ∈ R, traceScore k.val A + traceScore k.val B < 0 :=
    fail k.val k.property
  choose B hB hn using g
  let Q := Z.attach.image B
  have sub : Q ⊆ R := by
    intro b h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact hB k
  have card : Q.card ≤ Z.card := by
    simpa only [card_attach] using (card_image_le (f := B) (s := Z.attach))
  obtain ⟨k,hk,hpos⟩ := checked A Q card ha hb hc (fun b h => hrows b (sub h))
    (fun b hb' d hd' ne => hp b (sub hb') d (sub hd') ne)
  let u : Z := ⟨k,hk⟩
  exact (not_lt_of_ge (hpos (B u) (mem_image.mpr ⟨u,mem_attach _ _,rfl⟩))) (hn u)

#print axioms traceCertificate_of_bounded
end UnionClosedBoundary
