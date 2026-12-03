import ExactPathTotal
import MatchingTotal

namespace PathMaximalRoman
open Finset SimpleGraph
open private edge_iff from MatchingTotal
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

def leftIndex (n i : ℕ) : ℕ := min (3*i+1) (n-2)

private theorem left_bounds (n i : ℕ) (hn : 2≤n) (hi : i<(n+1)/3) :
    3*i≤leftIndex n i ∧ leftIndex n i≤3*i+1 ∧ leftIndex n i+1<n := by
  unfold leftIndex
  omega

def chosenLeft {n : ℕ} (hn : 2≤n) (i : Fin ((n+1)/3)) : Fin n :=
  ⟨leftIndex n i.val,by have := (left_bounds n i.val hn i.isLt).2.2; omega⟩

def chosenRight {n : ℕ} (hn : 2≤n) (i : Fin ((n+1)/3)) : Fin n :=
  ⟨leftIndex n i.val+1,(left_bounds n i.val hn i.isLt).2.2⟩

private theorem index_hit {n x : ℕ} (hn : 2≤n) (h : x+1<n) :
    ∃ i : Fin ((n+1)/3),
      x=(chosenLeft hn i).val ∨ x=(chosenRight hn i).val ∨ x+1=(chosenLeft hn i).val := by
  let i : Fin ((n+1)/3) := ⟨x/3,by omega⟩
  refine ⟨i,?_⟩
  change x=leftIndex n (x/3) ∨ x=leftIndex n (x/3)+1 ∨ x+1=leftIndex n (x/3)
  unfold leftIndex
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def chosenPair {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) (i : Fin ((n+1)/3)) : Finset V :=
  {F (chosenLeft hn i),F (chosenRight hn i)}

private theorem block_of {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G)
    (i : Fin ((n+1)/3)) {v : V} (h : v∈chosenPair hn F i) :
    (F.symm v).val/3=i.val := by
  have hv : v=F (chosenLeft hn i) ∨ v=F (chosenRight hn i) := by simpa [chosenPair] using h
  have bounds := left_bounds n i.val hn i.isLt
  rcases hv with ev|ev <;> rw [ev,F.symm_apply_apply]
  · change leftIndex n i.val / 3=i.val
    omega
  · change (leftIndex n i.val+1) / 3=i.val
    omega

private theorem hit_pair {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G)
    (x y : Fin n) (xy : x.val+1=y.val) :
    ∃ i,¬Disjoint ({F x,F y}:Finset V) (chosenPair hn F i) := by
  obtain ⟨i,hh⟩ := index_hit hn (xy ▸ y.isLt)
  refine ⟨i,Finset.not_disjoint_iff.mpr ?_⟩
  rcases hh with a|b|c
  · have q : x=chosenLeft hn i := Fin.ext a
    refine ⟨F x,mem_insert_self _ _,?_⟩
    rw [q]
    exact mem_insert_self _ _
  · have q : x=chosenRight hn i := Fin.ext b
    refine ⟨F x,mem_insert_self _ _,?_⟩
    rw [q]
    exact mem_insert_of_mem (mem_singleton_self _)
  · have q : y=chosenLeft hn i := Fin.ext (xy.symm.trans c)
    refine ⟨F y,mem_insert_of_mem (mem_singleton_self _),?_⟩
    rw [q]
    exact mem_insert_self _ _

theorem finite_matching_witness [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hn : 2≤n) (F : pathGraph n ≃g G) :
    ∃ M : MatchingTotal.Family V,MatchingTotal.MaxMatching (MatchingTotal.edges G) M ∧
      M.card≤(n+1)/3 := by
  let P := chosenPair hn F
  let M := (univ : Finset (Fin ((n+1)/3))).image P
  have inE : M⊆MatchingTotal.edges G := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (edge_iff G _).mpr ⟨_,_,F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl)),rfl⟩
  have mDisjoint : MatchingTotal.Matching M := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    apply Finset.disjoint_left.mpr
    intro v vi vj
    exact ne (congrArg P (Fin.ext ((block_of hn F i vi).symm.trans (block_of hn F j vj))))
  have hits : MatchingTotal.Hits M (MatchingTotal.edges G) := by
    intro e he
    obtain ⟨u,v,ad,rfl⟩ := (edge_iff G _).mp he
    obtain ⟨x,rfl⟩ := F.surjective u
    obtain ⟨y,rfl⟩ := F.surjective v
    rcases pathGraph_adj.mp (F.map_rel_iff.mp ad) with h|h
    · obtain ⟨i,d⟩ := hit_pair hn F x y h
      exact ⟨P i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,d⟩
    · obtain ⟨i,d⟩ := hit_pair hn F y x h
      have new : ¬Disjoint ({F x,F y}:Finset V) (P i) :=
        (insert_comm (F y) (F x) (∅ : Finset V)) ▸ d
      exact ⟨P i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,new⟩
  have b : M.card≤(univ : Finset (Fin ((n+1)/3))).card := card_image_le
  exact ⟨M,⟨inE,mDisjoint,hits⟩,b.trans (by simp)⟩

#print axioms finite_matching_witness
end PathMaximalRoman
