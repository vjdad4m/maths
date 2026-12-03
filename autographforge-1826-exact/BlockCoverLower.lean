import ClawFreeDegreeCoverBound

namespace BlockCoverLower
open Finset SimpleGraph ClawFreeEdgeCover ClawFreeDegreeCoverBound
open scoped Sym2 BigOperators
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [Fintype I]
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def block [DecidableEq I] (f : V→I) (i : I) : Finset V :=
  univ.filter (fun v=>f v=i)

theorem size_bound {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq I]
    (f : V→I) (closed : ∀ a b,G.Adj a b → f a=f b)
    (E : Finset (Sym2 V)) (inG : E⊆G.edgeFinset) (cov : Covered E) :
    (∑ i : I,((block f i).card+1)/2)≤E.card := by
  classical
  let F (i : I) := E.filter (fun e=>∃ x : V,x∈e ∧ f x=i)
  have within (i : I) : block f i⊆(F i).biUnion Sym2.toFinset := by
    intro x xm
    obtain ⟨e,eE,em⟩ := cov x
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨eE,x,em,(mem_filter.mp xm).2⟩,Sym2.mem_toFinset.mpr em⟩
  have each (i : I) : ((block f i).card+1)/2≤(F i).card := by
    have h := (card_le_card (within i)).trans (card_biUnion_le (s:=F i) (t:=Sym2.toFinset))
    have b : (∑ e∈F i,e.toFinset.card)≤∑ _e∈F i,(2:ℕ) := by
      apply sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split <;> decide
    rw [sum_const,Nat.nsmul_eq_mul] at b
    omega
  have disj : ((univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    obtain ⟨inE,x,hx,ix⟩ := mem_filter.mp ei
    obtain ⟨_,y,hy,jy⟩ := mem_filter.mp ej
    have h : f x=f y := by
      induction e using Sym2.inductionOn with
      | _ a b =>
        have g := closed _ _ (G.mem_edgeFinset.mp (inG inE))
        rcases Sym2.mem_iff.mp hx with rfl|rfl <;>
        rcases Sym2.mem_iff.mp hy with rfl|rfl
        · rfl
        · exact g
        · exact g.symm
        · rfl
    exact ne (ix.symm.trans (h.trans jy))
  have union : (univ.biUnion F)⊆E := by
    intro e q
    obtain ⟨i,_,h⟩ := mem_biUnion.mp q
    exact (mem_filter.mp h).1
  have z := card_le_card union
  rw [card_biUnion disj] at z
  exact (sum_le_sum (fun i _=>each i)).trans z

#print axioms size_bound
end BlockCoverLower
