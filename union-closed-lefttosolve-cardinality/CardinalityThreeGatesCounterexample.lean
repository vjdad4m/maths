import CardinalitySmall
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset

private def exampleGateSet : Finset (Fin 16) := {0,1,2}
private def exampleAnchor : Finset (Fin 16) := {0,1,2,3}

private def exteriorBlock : Finset (Fin 16) := univ.filter (fun x => 4≤x.val)

/-- Bit masks for the empty exterior, one-point-deleted exteriors
with four assigned to each gate, and the full exterior. -/
private def masks : Finset ℕ :=
  {0,15,32752,32756,32767,49136,49140,49151,
    57328,57332,57343,61424,61428,61439,63472,63474,
    63487,64496,64498,64511,65008,65010,65023,65264,
    65266,65279,65392,65393,65407,65456,65457,65471,
    65488,65489,65503,65504,65505,65519,65520,65521,
    65522,65523,65524,65525,65526,65527,65535}

private def asSet (n : ℕ) : Finset (Fin 16) :=
  univ.filter (fun x => n.testBit x.val)

private def exampleFamily : Finset (Finset (Fin 16)) := masks.image asSet

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem masks_closed : ∀ n∈masks,∀ m∈masks,n|||m∈masks := by
  decide

private theorem asSet_union (n m : ℕ) : asSet n∪asSet m=asSet (n|||m) := by
  ext x
  simp [asSet,Nat.testBit_or]

private theorem example_closed :
    ∀ A∈exampleFamily,∀ B∈exampleFamily,A∪B∈exampleFamily := by
  intro A ah B bh
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ah
  obtain ⟨m,hm,rfl⟩ := mem_image.mp bh
  rw [asSet_union]
  exact mem_image.mpr ⟨n|||m,masks_closed n hn m hm,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem mask_shape : ∀ n∈masks,
    n.testBit 3=false ∨ ∀ x∈exampleAnchor, n.testBit (x:Fin 16).val=true := by decide

private theorem example_shape :
    ∀ A∈exampleFamily,A∩exampleAnchor⊆exampleGateSet ∨ exampleAnchor⊆A := by
  intro A ah
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ah
  rcases mask_shape n hn with cut|full
  · left
    intro x hx
    obtain ⟨hx,hT⟩ := mem_inter.mp hx
    unfold asSet at hx
    have h3 : x≠3 := by
      rintro rfl
      have hb := (mem_filter.mp hx).2
      change n.testBit 3 = true at hb
      simp [cut] at hb
    simp only [exampleGateSet,exampleAnchor,mem_insert,mem_singleton] at hT ⊢
    tauto
  · right
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,full x hx⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem example_computations :
    exampleFamily.card=47 ∧
    exampleGateSet⊂exampleAnchor ∧
    exampleGateSet.card=3 ∧ exampleAnchor.card=4 ∧ exampleAnchor∈exampleFamily ∧
    (∀ x∈exampleGateSet,score exampleFamily x= -1) ∧
    score exampleFamily 3 = -217 ∧
    (∀ x∈exteriorBlock,0≤score exampleFamily x) := by
  decide

/-- A genuine three-gate anchor may have no witness anywhere in the
anchor. The exterior points are witnesses, so this does not disprove
the union-closed conjecture. -/
theorem three_untied_gates_not_always_anchor_witnesses :
    ∃ (F : Finset (Finset (Fin 16))) (T G : Finset (Fin 16)),
      F.card=47 ∧ G⊂T ∧ G.card=3 ∧ T.card=4 ∧ T∈F ∧
      (∀ A∈F,∀ B∈F,A∪B∈F) ∧
      (∀ A∈F,A∩T⊆G ∨ T⊆A) ∧
      (∀ x∈T,score F x<0) ∧
      (∀ x∉T,0≤score F x) := by
  obtain ⟨sz,sub,gc,tc,tf,gates,privateScore,extScore⟩ := example_computations
  refine ⟨exampleFamily,exampleAnchor,exampleGateSet,sz,sub,gc,tc,tf,example_closed,example_shape,?_,?_⟩
  · intro x xT
    by_cases gx : x∈exampleGateSet
    · rw [gates x gx]
      decide
    have real : x=3 := by
      simp only [exampleAnchor,exampleGateSet,mem_insert,mem_singleton] at xT gx
      rcases xT with h|h|h|h
      · exact False.elim (gx (Or.inl h))
      · exact False.elim (gx (Or.inr (Or.inl h)))
      · exact False.elim (gx (Or.inr (Or.inr h)))
      · exact h
    rw [real,privateScore]
    decide
  · intro x xT
    apply extScore
    have card : 4≤x.val := by
      by_contra! small
      have xcases : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 := by omega
      apply xT
      rcases xcases with h|h|h|h
      · have e : x=0 := Fin.ext h
        simp [e,exampleAnchor]
      · have e : x=1 := Fin.ext h
        simp [e,exampleAnchor]
      · have e : x=2 := Fin.ext h
        simp [e,exampleAnchor]
      · have e : x=3 := Fin.ext h
        simp [e,exampleAnchor]
    simp [exteriorBlock,card]

#print axioms three_untied_gates_not_always_anchor_witnesses
end UnionClosedBoundary
