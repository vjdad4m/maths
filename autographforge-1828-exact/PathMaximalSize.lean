import PathMaximalRoman

namespace PathMaximalSize
open Finset SimpleGraph PathMaximalRoman ClawFreeTree
open private edge_iff from MatchingTotal
open scoped BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def first {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val,by have := i.isLt; omega⟩
def second {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩

def pair {n : ℕ} (F : pathGraph n ≃g G) (i : Fin (n-1)) : Finset V :=
  {F (first i),F (second i)}

private theorem each_edge {n : ℕ} (F : pathGraph n ≃g G) (i : Fin (n-1)) :
    pair F i∈MatchingTotal.edges G :=
  (edge_iff G _).mpr ⟨_,_,F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl)),rfl⟩

private theorem edge_index {n : ℕ} (F : pathGraph n ≃g G) {e : Finset V}
    (h : e∈MatchingTotal.edges G) : ∃ i,e=pair F i := by
  obtain ⟨u,v,uv,rfl⟩ := (edge_iff G e).mp h
  obtain ⟨x,rfl⟩ := F.surjective u
  obtain ⟨y,rfl⟩ := F.surjective v
  rcases pathGraph_adj.mp (F.map_rel_iff.mp uv) with eq|eq
  · let i : Fin (n-1) := ⟨x.val,by have := y.isLt; omega⟩
    have fx : first i=x := rfl
    have sy : second i=y := Fin.ext eq
    exact ⟨i,by simp [pair,fx,sy]⟩
  · let i : Fin (n-1) := ⟨y.val,by have := x.isLt; omega⟩
    have fy : first i=y := rfl
    have sx : second i=x := Fin.ext eq
    exact ⟨i,by rw [pair,fy,sx]; exact insert_comm (F x) (F y) (∅ : Finset V)⟩

private theorem index_displacement {n : ℕ} (F : pathGraph n ≃g G) {i j : Fin (n-1)}
    (notdis : ¬Disjoint (pair F i) (pair F j)) :
    i.val=j.val-1 ∨ i.val=j.val ∨ i.val=j.val+1 := by
  obtain ⟨v,vi,vj⟩ := Finset.not_disjoint_iff.mp notdis
  have a : v=F (first i) ∨ v=F (second i) := by simpa [pair] using vi
  have b : v=F (first j) ∨ v=F (second j) := by simpa [pair] using vj
  rcases a with a|a <;> rcases b with b|b
  · exact .inr (.inl (congrArg (fun z : Fin n=>z.val) (F.injective (a.symm.trans b))))
  · exact .inr (.inr (congrArg (fun z : Fin n=>z.val) (F.injective (a.symm.trans b))))
  · have z := congrArg (fun z : Fin n=>z.val) (F.injective (a.symm.trans b))
    change i.val+1=j.val at z
    exact .inl (by omega)
  · have z := congrArg (fun z : Fin n=>z.val) (F.injective (a.symm.trans b))
    change i.val+1=j.val+1 at z
    exact .inr (.inl (by omega))

theorem minimum_lower {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G)
    (M : MatchingTotal.Family V) (mx : MatchingTotal.MaxMatching (MatchingTotal.edges G) M) :
    (n+1)/3≤M.card := by
  let hit (e : Finset V) : Finset (Fin (n-1)) := univ.filter fun i=>¬Disjoint (pair F i) e
  have cap (e : Finset V) (he : e∈M) : (hit e).card≤3 := by
    obtain ⟨j,rfl⟩ := edge_index F (mx.1 he)
    let h := (hit (pair F j)).image Fin.val
    have eq : h.card=(hit (pair F j)).card := card_image_of_injective _ Fin.val_injective
    have sub : h⊆({j.val-1,j.val,j.val+1}:Finset ℕ) := by
      intro i hi
      obtain ⟨e,m,rfl⟩ := mem_image.mp hi
      exact (by simpa using index_displacement F (mem_filter.mp m).2)
    have bound : ({j.val-1,j.val,j.val+1}:Finset ℕ).card≤3 := by
      have p := card_insert_le (j.val-1) ({j.val,j.val+1}:Finset ℕ)
      have q := card_insert_le j.val ({j.val+1}:Finset ℕ)
      simp only [card_singleton] at q
      omega
    exact eq ▸ (card_le_card sub).trans bound
  have all : (univ : Finset (Fin (n-1)))⊆M.biUnion hit := by
    intro i _
    obtain ⟨e,mem,dis⟩ := mx.2.2 _ (each_edge F i)
    exact mem_biUnion.mpr ⟨e,mem,mem_filter.mpr ⟨mem_univ _,dis⟩⟩
  have q := (card_le_card all).trans (card_biUnion_le (s:=M) (t:=hit))
  rw [card_univ,Fintype.card_fin] at q
  have c : (∑ e∈M,(hit e).card)≤∑ _e∈M,(3:ℕ) := sum_le_sum (fun e h=>cap e h)
  rw [sum_const,Nat.nsmul_eq_mul] at c
  omega

theorem exact_value {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    minimumMaximal G=(n+1)/3 := by
  obtain ⟨M,m,h⟩ := finite_matching_witness hn F
  have e : M.card∈MaximalSizes G := ⟨M,m,rfl⟩
  refine le_antisymm ((Nat.sInf_le e).trans h) ?_
  obtain ⟨P,p,s⟩ := Nat.sInf_mem (show (MaximalSizes G).Nonempty from ⟨M.card,e⟩)
  change P.card=minimumMaximal G at s
  exact (minimum_lower hn F P p).trans_eq s

#print axioms exact_value
end PathMaximalSize
