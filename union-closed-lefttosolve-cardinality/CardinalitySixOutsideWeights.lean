import CardinalityWeightedSmallClique
import CardinalityFiniteMask
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary
open Finset FiniteMask
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

private def sixRank (a : ℕ) : ℕ :=
  (0x6554544354434332544343324332322154434332433232214332322132212110 >>> (4*a)) % 16

private theorem sixRank_eq (a : ℕ) (h : a<64) :
    sixRank a=(decode 6 a).card := by
  exact (show ∀ b : Fin 64,sixRank b.val=(decode 6 b.val).card from by decide +kernel) ⟨a,h⟩

private def outsideBoard : List ℕ := (List.range 64).filter (fun a => sixRank a==3 || sixRank a==4)

private def outsideCompatible (a b : ℕ) : Bool := !(sixRank (a|||b)==5)

private theorem checked : searchWeightedClique outsideCompatible sixRank 4 35 17 outsideBoard=false := by
  decide +kernel

/-- Among subsets of six points, a union-closed family avoiding size
five has at most 16 total points counted over its size-three and
size-four members. The exact clique check only uses the incompatibility
of any two members whose union would have size five. -/
theorem six_no_five_triples_quads_weight
    (H : Finset (Finset (Fin 6))) (cl : ∀ A∈H,∀ B∈H,A∪B∈H)
    (no5 : ∀ A∈H,A.card≠5) :
    (∑ A∈H.filter (fun A => A.card=3 ∨ A.card=4),A.card)≤16 := by
  classical
  let Q := H.filter (fun A => A.card=3 ∨ A.card=4)
  let R := Q.image code
  have rB (a : ℕ) (ar : a∈R) : a∈outsideBoard := by
    obtain ⟨A,aQ,rfl⟩ := mem_image.mp ar
    have lt : code A<64 := code_lt A
    have rk : sixRank (code A)=A.card := by rw [sixRank_eq _ lt,decode_code]
    rcases (mem_filter.mp aQ).2 with a|a <;> simp [outsideBoard,lt,rk,a]
  have r4 (a : ℕ) (ar : a∈R) : sixRank a≤4 := by
    have h := (List.mem_filter.mp (rB a ar)).2
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    omega
  have compat (a : ℕ) (ar : a∈R) (b : ℕ) (br : b∈R) (_ : a≠b) :
      outsideCompatible a b=true := by
    obtain ⟨A,aQ,rfl⟩ := mem_image.mp ar
    obtain ⟨B,bQ,rfl⟩ := mem_image.mp br
    have lt : code A ||| code B <64 := Nat.or_lt_two_pow (code_lt A) (code_lt B)
    have eq : sixRank (code A ||| code B)=(A∪B).card := by
      rw [sixRank_eq _ lt,decode_union,decode_code,decode_code]
    have n := no5 (A∪B) (cl _ (mem_filter.mp aQ).1 _ (mem_filter.mp bQ).1)
    simp [outsideCompatible,eq,n]
  have val : (∑ a∈R,sixRank a)≤16 := by
    by_contra! p
    have h := searchWeightedClique_complete outsideCompatible sixRank 4 35 17 outsideBoard
      (by decide) R rB r4 (by omega) compat
    rw [checked] at h
    contradiction
  rw [show R=Q.image code from rfl,sum_image (fun a _ b _ e => code_injective e)] at val
  change (∑ A∈Q,A.card)≤16
  refine le_trans ?_ val
  apply le_of_eq
  apply sum_congr rfl
  intro A _
  rw [sixRank_eq _ (code_lt A),decode_code]

/-- A finite six-point support may be relabelled without assuming the
ambient type is finite. -/
theorem six_no_five_triples_quads_weight_on
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (O : Finset V)
    (o6 : O.card=6) (sub : ∀ A∈F,A⊆O)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F) (no5 : ∀ A∈F,A.card≠5) :
    (∑ A∈F.filter (fun A => A.card=3 ∨ A.card=4),A.card)≤16 := by
  classical
  let e : O ≃ Fin 6 := Fintype.equivFinOfCardEq ((Fintype.card_coe O).trans o6)
  let φ (A : Finset V) : Finset (Fin 6) := (A.subtype (fun x => x∈O)).map e.toEmbedding
  let H := F.image φ
  have card (A : Finset V) (aF : A∈F) : (φ A).card=A.card := by
    unfold φ
    rw [card_map,card_subtype,filter_eq_self.mpr (sub A aF)]
  have join (A B : Finset V) : φ (A∪B)=φ A∪φ B := by
    have eq : (A∪B).subtype (fun x => x∈O)=A.subtype (fun x => x∈O)∪B.subtype (fun x => x∈O) := by
      ext x
      simp [Finset.mem_subtype]
    unfold φ
    rw [eq,map_union]
  have inj : Set.InjOn φ F := by
    intro A aF B bF eq
    ext x
    by_cases o : x∈O
    · have key := congrArg (fun W : Finset (Fin 6) => e ⟨x,o⟩∈W) eq
      simpa [φ,Finset.mem_subtype] using key
    · exact ⟨fun a => (o (sub A aF a)).elim,fun b => (o (sub B bF b)).elim⟩
  have closed : ∀ A∈H,∀ B∈H,A∪B∈H := by
    intro A a B b
    obtain ⟨A,aF,rfl⟩ := mem_image.mp a
    obtain ⟨B,bF,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨A∪B,cl _ aF _ bF,join _ _⟩
  have h5 : ∀ A∈H,A.card≠5 := by
    intro A a
    obtain ⟨A,aF,rfl⟩ := mem_image.mp a
    rw [card A aF]
    exact no5 A aF
  have match_set : H.filter (fun A => A.card=3 ∨ A.card=4) =
      (F.filter (fun A => A.card=3 ∨ A.card=4)).image φ := by
    ext A
    constructor
    · intro a
      obtain ⟨aH,ar⟩ := mem_filter.mp a
      obtain ⟨B,bF,rfl⟩ := mem_image.mp aH
      rw [card B bF] at ar
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨bF,ar⟩,rfl⟩
    · intro a
      obtain ⟨B,b,rfl⟩ := mem_image.mp a
      obtain ⟨bF,ar⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_image_of_mem _ bF,by rwa [card B bF]⟩
  have h := six_no_five_triples_quads_weight H closed h5
  rw [match_set,sum_image (fun a aM b bM => inj (mem_filter.mp aM).1 (mem_filter.mp bM).1)] at h
  rw [sum_congr rfl (fun A m => card A (mem_filter.mp m).1)] at h
  exact h

#print axioms six_no_five_triples_quads_weight_on
#print axioms six_no_five_triples_quads_weight
end UnionClosedBoundary
