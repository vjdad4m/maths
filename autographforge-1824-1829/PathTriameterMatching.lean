import TriangleFreeTriameterSharp
import PathMatchingCover

namespace PathTriameterMatching
open Finset SimpleGraph ClawFreeTree
open scoped Sym2

theorem twice_matching_le_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 2*matchingNumber G≤Fintype.card V := by
  let A : Set ℕ := {m | ∃ M : MatchingTotal.Family V,
    M⊆MatchingTotal.edges G ∧ MatchingTotal.Matching M ∧ M.card=m}
  suffices cap : ∀ t∈A,t≤Fintype.card V/2 by
    have ex : A.Nonempty := ⟨0,∅,empty_subset _,fun _ h=>by simp at h,rfl⟩
    have h := csSup_le ex cap
    change matchingNumber G≤Fintype.card V/2 at h
    omega
  rintro t ⟨M,sub,m,rfl⟩
  have sz (p : Finset V) (pm : p∈M) : p.card=2 := by
    obtain ⟨e,em,rfl⟩ := mem_image.mp (sub pm)
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.toFinset_mk_eq]
      have adj : G.Adj a b := G.mem_edgeFinset.mp em
      exact card_pair adj.ne
  have pd : (M : Set (Finset V)).PairwiseDisjoint id := fun a am b bm e=>m a am b bm e
  have count := card_le_univ (M.biUnion id)
  rw [card_biUnion pd] at count
  simp only [id_eq] at count
  rw [sum_congr rfl sz,sum_const,Nat.nsmul_eq_mul] at count
  omega

private abbrev P := pathGraph 4
private instance : DecidableRel P.Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem normalized1829_false : P.Connected ∧ (∀ v : Fin 4,P.degree v≤3) ∧
    TriangleFreeTriameter.triameter P=6 ∧
    ¬TriangleFreeTriameter.triameter P≤matchingNumber P+1 := by
  refine ⟨pathGraph_connected 3,by decide +kernel,IndependentRadialPacking.path_four_sharp,?_⟩
  have m := twice_matching_le_order P
  rw [Fintype.card_fin] at m
  rw [IndependentRadialPacking.path_four_sharp]
  omega

#print axioms normalized1829_false
end PathTriameterMatching
