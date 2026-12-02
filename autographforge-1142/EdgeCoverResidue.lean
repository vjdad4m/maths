import CubicResidue
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A connected triangle-free cubic graph with 24 vertices. Deleting a
single central vertex leaves three odd branches of sizes 7, 7 and 9. -/
namespace EdgeCoverResidue
open Finset SimpleGraph
abbrev V := Fin 24
abbrev E := Fin 36
def endsPair : E → V × V :=
  ![(0,7),(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),
    (1,7),(4,7),(0,14),(8,12),(8,13),(9,11),(9,12),(9,13),(10,11),
    (10,12),(10,13),(8,14),(11,14),(0,23),(15,17),(15,19),(16,18),(16,20),
    (17,18),(17,21),(18,22),(19,20),(19,21),(20,22),(21,22),(15,23),(16,23)]
def mask : V → ℕ := ![8405120,224,112,112,140,14,14,19,28672,14336,14336,17920,1792,1792,2305,9043968,9699328,2392064,4390912,3178496,4784128,4849664,3407872,98305]
private def parent : V → V := ![0,7,4,4,7,1,1,0,14,11,11,14,8,8,0,23,23,15,16,15,16,17,18,0]
private def level : V → ℕ := ![0,2,3,3,2,3,3,1,2,3,3,2,3,3,1,2,2,3,3,3,3,4,4,1]
def cover0 : Finset E := {0,1,3,8,11,12,14,19,22,23,25,30,33}

def ends (i : E) : Finset V := {(endsPair i).1,(endsPair i).2}
theorem distinct : ∀ i : E, (endsPair i).1 ≠ (endsPair i).2 := by decide
theorem ends_inj : Function.Injective ends := by decide +revert

def A (v w : V) : Prop := (mask v).testBit w.val = true
instance (v w : V) : Decidable (A v w) := inferInstanceAs (Decidable ((mask v).testBit w.val = true))
private theorem a_symm : ∀ v w, A v w → A w v := by decide
private theorem a_loop : ∀ v, ¬A v v := by decide
def G : SimpleGraph V where
  Adj := A
  symm := ⟨a_symm⟩
  loopless := ⟨a_loop⟩
instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel A)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem edge_list_exact : ∀ u v : V, G.Adj u v ↔ ∃ e : E, ends e={u,v} := by decide

private theorem parent_spec : ∀ v : V, v≠0 → G.Adj (parent v) v ∧ level (parent v)<level v := by decide
theorem connected : G.Connected := by
  have H (v : V) : G.Reachable 0 v := by
    induction hn : level v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v=0
      · subst v; exact .rfl
      · have ⟨e,lt⟩ := parent_spec v hv
        exact (ih (level (parent v)) (hn ▸ lt) (parent v) rfl).trans e.reachable
  exact SimpleGraph.Connected.mk fun u v => (H u).symm.trans (H v)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem trianglefree : ∀ u v w : V,G.Adj u v → G.Adj u w → ¬G.Adj v w := by decide

theorem cubic : ∀ v, G.degree v=3 := by decide
theorem exact_replay : CubicResidue.Replay ((univ : Finset V).val.map (fun v => G.degree v)) 6 :=
  CubicResidue.degrees_of_cubic G cubic 6 (by decide)

def Covers (S : Finset E) (U : Finset V) : Prop := ∀ v∈U, ∃ e∈S, v∈ends e
def EdgeCover (S : Finset E) : Prop := Covers S univ

def B₁ : Finset V := univ.filter (fun v => 1≤v.val ∧ v.val≤7)
def B₂ : Finset V := univ.filter (fun v => 8≤v.val ∧ v.val≤14)
def B₃ : Finset V := univ.filter (fun v => 15≤v.val)
def Inc (U : Finset V) : Finset E := univ.filter (fun e => ¬Disjoint (ends e) U)

theorem independent_buckets :
    Disjoint (Inc B₁) (Inc B₂) ∧ Disjoint (Inc B₁) (Inc B₃) ∧ Disjoint (Inc B₂) (Inc B₃) := by
  decide

private theorem covers_bucket {S : Finset E} {U : Finset V} (h : EdgeCover S) :
    U.card ≤ 2*(S ∩ Inc U).card := by
  have cov : U ⊆ (S ∩ Inc U).biUnion ends := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := h x (mem_univ _)
    have hI : e∈Inc U := mem_filter.mpr ⟨mem_univ _, Finset.not_disjoint_iff.mpr ⟨x,hxe,hx⟩⟩
    exact mem_biUnion.mpr ⟨e,mem_inter.mpr ⟨he,hI⟩,hxe⟩
  have hB := card_biUnion_le_card_mul (S ∩ Inc U) ends 2
    (fun e _ => by rw [ends,card_pair (distinct e)])
  exact (card_le_card cov).trans (by simpa [Nat.mul_comm] using hB)

theorem edgeCover_min {S : Finset E} (hS : EdgeCover S) : 13≤S.card := by
  let S₁ := S ∩ Inc B₁
  let S₂ := S ∩ Inc B₂
  let S₃ := S ∩ Inc B₃
  have h₁ : B₁.card ≤ 2*S₁.card := covers_bucket hS
  have h₂ : B₂.card ≤ 2*S₂.card := covers_bucket hS
  have h₃ : B₃.card ≤ 2*S₃.card := covers_bucket hS
  have E₁ : B₁.card=7 := by decide
  have E₂ : B₂.card=7 := by decide
  have E₃ : B₃.card=9 := by decide
  rw [E₁] at h₁
  rw [E₂] at h₂
  rw [E₃] at h₃
  have h₁₂ : Disjoint S₁ S₂ := independent_buckets.1.mono inter_subset_right inter_subset_right
  have h₁₃ : Disjoint S₁ S₃ := independent_buckets.2.1.mono inter_subset_right inter_subset_right
  have h₂₃ : Disjoint S₂ S₃ := independent_buckets.2.2.mono inter_subset_right inter_subset_right
  have ss : ((S₁∪S₂)∪S₃) ⊆ S := union_subset
    (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have c := card_le_card ss
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h₁₃,h₂₃⟩),card_union_of_disjoint h₁₂] at c
  omega

theorem edgeCover_exact : cover0.card=13 ∧ EdgeCover cover0 := by
  change _ ∧ ∀ v∈(univ : Finset V),∃ e∈cover0,v∈ends e
  decide

theorem normalized_1142 :
    G.Connected ∧ (∀ u v w : V,G.Adj u v → G.Adj u w → ¬G.Adj v w) ∧
    (∀ v, G.degree v=3) ∧
    CubicResidue.Replay ((univ : Finset V).val.map (fun v => G.degree v)) 6 ∧
    (∃ S, S.card=13 ∧ EdgeCover S) ∧ (∀ S, EdgeCover S → 13≤S.card) :=
  ⟨connected,trianglefree,cubic,exact_replay,⟨cover0,edgeCover_exact⟩,fun _ => edgeCover_min⟩

#print axioms normalized_1142
end EdgeCoverResidue
