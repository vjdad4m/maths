import DagSeparatedSink

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures DagLeafTails
open private erase_outdeg_eq from DagDegreeSignatures
open private outs outs_card from DagLeafTails
open scoped BigOperators

namespace DagBiDegreeSignatures
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem signature_decompose {G : Graph n} (gl : Loopless G) (p j : Fin n) :
    degreeSignature G p j=tailCode (outdeg G p) j+headCode G p j := by
  let D := degreeSet G univ (j.val+1)
  let U := degreeSet G (univ.erase p) (j.val+1)
  let W := univ.filter (fun v=>G v p=true ∧ outdeg G v=j.val+1)
  let Q : Finset (Fin n) := if j.val+1≤outdeg G p then {p} else ∅
  have sub : U⊆D := by
    intro v hv
    have a := (mem_filter.mp hv).2
    change j.val+1≤indeg (transpose G) (univ.erase p) v at a
    rw [erase_outdeg_eq] at a
    exact mem_filter.mpr ⟨mem_univ _,a.trans (Nat.sub_le _ _)⟩
  have e : D\U=Q∪W := by
    ext v
    simp only [mem_sdiff,D,U,W,degreeSet,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    change ((j.val+1≤outdeg G v) ∧ ¬(v≠p ∧ j.val+1≤indeg (transpose G) (univ.erase p) v)) ↔
      v∈Q ∨ (G v p=true ∧ outdeg G v=j.val+1)
    by_cases vp : v=p
    · subst v
      by_cases h : j.val+1≤outdeg G p <;> simp [Q,h,gl p]
    · rw [erase_outdeg_eq]
      have ne : p≠v := Ne.symm vp
      by_cases h : j.val+1≤outdeg G p
      all_goals by_cases ed : G v p=true <;> simp [Q,h,ed,vp,ne] <;> omega
  have disj : Disjoint Q W := by
    refine disjoint_left.mpr ?_
    intro v qm wm
    have eq : v=p := by
      by_cases h : j.val+1≤outdeg G p <;> simp [Q,h] at qm
      exact qm
    subst v
    exact Bool.false_ne_true ((gl p).symm.trans (mem_filter.mp wm).2.1)
  have q : Q.card=tailCode (outdeg G p) j := by
    by_cases h : j.val+1≤outdeg G p <;> simp [Q,tailCode,h]
  change D.card-U.card=tailCode (outdeg G p) j+W.card
  rw [←card_sdiff_of_subset sub,e,card_union_of_disjoint disj,q]

private theorem tail_sum (n k : ℕ) (kn : k≤n) :
    (∑ j : Fin n,tailCode k j)=k := by
  let take : Fin k ↪ Fin n :=
    ⟨fun x=>⟨x.val,x.isLt.trans_le kn⟩,fun x y e=>by
      have eq : x.val=y.val := congrArg (fun v : Fin n=>v.val) e
      exact Fin.ext eq⟩
  have e : univ.filter (fun j : Fin n=>j.val+1≤k)=univ.map take := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro q
      exact ⟨⟨j.val,by omega⟩,Fin.ext rfl⟩
    · rintro ⟨x,rfl⟩
      change x.val+1≤k
      have h := x.isLt
      omega
  unfold tailCode
  rw [←sum_filter,e,sum_const,card_map,card_univ,Fintype.card_fin]
  simp

private theorem head_sum {G : Graph (n+1)} (gl : Loopless G) (p : Fin (n+1)) :
    (∑ j : Fin (n+1),headCode G p j)=indeg G univ p := by
  classical
  have expand (j : Fin (n+1)) : headCode G p j =
      ∑ v : Fin (n+1), if G v p=true ∧ outdeg G v=j.val+1 then (1:ℕ) else 0 := by
    unfold headCode
    exact (sum_boole (fun v : Fin (n+1)=>G v p=true ∧ outdeg G v=j.val+1) (univ : Finset (Fin (n+1)))).symm
  simp_rw [expand]
  rw [sum_comm]
  have point (v : Fin (n+1)) :
      (∑ j : Fin (n+1),if G v p=true ∧ outdeg G v=j.val+1 then (1:ℕ) else 0) =
        if G v p=true then 1 else 0 := by
    by_cases e : G v p=true
    · have t := tail_mem.mp (edge_tail gl e)
      have b : outdeg G v≤n := indeg_le (transpose G) v
      let a : Fin (n+1) := ⟨outdeg G v-1,by omega⟩
      have eq : outdeg G v=a.val+1 := by dsimp [a]; omega
      have h : (∑ j : Fin (n+1),if G v p=true ∧ outdeg G v=j.val+1 then (1:ℕ) else 0) =
          (if G v p=true ∧ outdeg G v=a.val+1 then (1:ℕ) else 0) := by
        apply sum_eq_single a
        · intro j _ ne
          apply if_neg
          intro f
          apply ne
          apply Fin.ext
          omega
        · simp
      rw [h,if_pos e,if_pos ⟨e,eq⟩]
    · simp [e]
  rw [sum_congr rfl (fun v _=>point v),sum_boole]
  change (outs (transpose G) p).card=indeg G univ p
  exact outs_card (G:=transpose G) gl p

theorem signature_sum {G : Graph (n+1)} (gl : Loopless G) (p : Fin (n+1)) :
    (∑ j : Fin (n+1),degreeSignature G p j)=outdeg G p+indeg G univ p := by
  have cap : outdeg G p≤n := indeg_le (transpose G) p
  simp_rw [signature_decompose gl]
  rw [sum_add_distrib,tail_sum _ _ (by omega),head_sum gl]

#print axioms signature_decompose
#print axioms signature_sum
end DagBiDegreeSignatures
