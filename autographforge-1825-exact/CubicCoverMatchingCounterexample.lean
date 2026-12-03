import CubicCoverMatchingVertexCover
import MatchingBranchPacking

namespace CubicCoverMatchingCounterexample
open Finset SimpleGraph ClawFreeTree
open scoped Sym2 BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def B (i : Fin 3) : Finset V :=
  univ.filter (fun v=>v≠0 ∧ bID v=i.val)

private theorem B_card : ∀ i : Fin 3,(B i).card=9 := by decide +kernel

private theorem edge_class : ∀ p∈MatchingTotal.edges G, 0∈p ∨ ∃ i : Fin 3,p⊆B i := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.toFinset_mk_eq]
    by_cases az : a=0
    · exact .inl (by simp [az])
    by_cases bz : b=0
    · exact .inl (by simp [bz])
    have adj := G.mem_edgeFinset.mp he
    change a≠b ∧ (base a b ∨ base b a) at adj
    have eq : bID a=bID b := by
      rcases adj.2 with ha|hb
      · rcases ha with hh|hh
        · exact (az hh.1).elim
        · exact hh.2.2.1
      · rcases hb with hh|hh
        · exact (bz hh.1).elim
        · exact hh.2.2.1.symm
    let i : Fin 3 := ⟨bID a,by have := a.isLt; unfold bID; omega⟩
    exact .inr ⟨i,by intro v j; rcases (by simpa using j : v=a ∨ v=b) with e|e
                     · simp [e,B,az,i]
                     · simp [e,B,bz,i,eq]⟩

private theorem upper_match (M : MatchingTotal.Family V) (sub : M⊆MatchingTotal.edges G)
    (mat : MatchingTotal.Matching M) : M.card≤13 := by
  have p := MatchingBranchPacking.cap G (0:V) B edge_class M sub mat
  have e : (∑ i : Fin 3,(B i).card/2)=12 := by simp [B_card]
  rwa [e] at p

theorem matching_upper : matchingNumber G≤13 := by
  let A : Set ℕ := {k|∃ M : MatchingTotal.Family V,M⊆MatchingTotal.edges G ∧ MatchingTotal.Matching M ∧ M.card=k}
  have bound : ∀ k∈A,k≤13 := by rintro _ ⟨M,s,m,rfl⟩; exact upper_match M s m
  have zero : 0∈A := ⟨∅,empty_subset _,fun _ p=>by simp at p,rfl⟩
  exact csSup_le ⟨0,zero⟩ bound

theorem row1825_false : G.Connected ∧ G.CliqueFree 4 ∧
    (∀ v : V,G.degree v=3) ∧ 4*matchingNumber G<3*coverNumber G := by
  refine ⟨connected,k4free,cubic,?_⟩
  rw [cover_exact]
  have z := matching_upper
  omega

#print axioms row1825_false
end CubicCoverMatchingCounterexample
