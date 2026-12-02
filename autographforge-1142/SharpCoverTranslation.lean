import MatchingTotal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The kernel-checked translation from a matching lower bound to an
edge-cover upper bound. The published matching lower bound is an explicit
hypothesis, not a local axiom. -/
namespace SharpCoverTranslation
open Finset SimpleGraph MatchingTotal
open scoped Sym2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def EdgeCover (E : Family V) : Prop := E⊆edges G ∧ ∀ v,∃ e∈E,v∈e

private theorem edge_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  induction p using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.toFinset_mk_eq]
    exact card_pair (G.mem_edgeFinset.mp hp).ne

private theorem edge_mem {a b : V} (e : G.Adj a b) : ({a,b}:Finset V)∈edges G :=
  mem_image.mpr ⟨s(a,b),G.mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

theorem cover_extend_matching (hi : ∀ a,∃ b,G.Adj a b)
    {M : Family V} (hM : M⊆edges G) (hm : Matching M) :
    ∃ E : Family V,EdgeCover G E ∧ E.card+M.card≤Fintype.card V := by
  classical
  let C := M.biUnion id
  let D := (univ : Finset V)\C
  choose f hf using hi
  let N := D.image (fun v=>({v,f v}:Finset V))
  have Ccard : C.card=2*M.card := by
    change (M.biUnion id).card=_
    rw [card_biUnion]
    · calc
        _ = ∑ _v∈M,2 := sum_congr rfl fun _ he=>edge_card G (hM he)
        _ = _ := by simp [Nat.mul_comm]
    · exact hm
  have nc : N.card≤D.card := card_image_le
  have e := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ,Ccard] at e
  change D.card + 2*M.card = Fintype.card V at e
  have u := card_union_le M N
  refine ⟨M∪N,⟨?_,?_⟩,by omega⟩
  · intro p hp
    rcases mem_union.mp hp with he|he
    · exact hM he
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact edge_mem G (hf a)
  · intro v
    by_cases h : v∈C
    · obtain ⟨p,hp,hpv⟩ := mem_biUnion.mp h
      exact ⟨p,mem_union_left _ hp,hpv⟩
    · have hD : v∈D := mem_sdiff.mpr ⟨mem_univ _,h⟩
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ hD),mem_insert_self _ _⟩

/-- Translation of the Henning--Löwenstein--Rautenbach matching bound
on connected triangle-free cubic graphs of order 4r. -/
theorem sharp_bound_from_matching (r : ℕ) (order : Fintype.card V=4*r)
    (hi : ∀ a,∃ b,G.Adj a b) {M : Family V} (hM : M⊆edges G)
    (hm : Matching M) (published : 11*Fintype.card V≤24*M.card+2) :
    ∃ E : Family V,EdgeCover G E ∧ E.card≤(13*r)/6 := by
  obtain ⟨E,hE,b⟩ := cover_extend_matching G hi hM hm
  refine ⟨E,hE,?_⟩
  omega

#print axioms cover_extend_matching
#print axioms sharp_bound_from_matching
end SharpCoverTranslation
