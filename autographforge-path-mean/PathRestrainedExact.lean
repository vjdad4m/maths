import PathRestrainedPacking
import ChordalRestrained
import PathMaximalSize

open Finset SimpleGraph ChordalRestrained PathRestrainedPacking ClawFreeTree PathMaximalRoman
open scoped BigOperators

namespace PathRestrainedExact
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def periodic (k : ℕ) : Finset ℕ := (range k).biUnion (fun i=>pair (3*i+1))

theorem periodic_mem {i k : ℕ} : i∈periodic k ↔ i<3*k ∧ i%3≠0 := by
  unfold periodic
  rw [mem_biUnion]
  simp only [mem_range,pair,mem_insert,mem_singleton]
  constructor
  · rintro ⟨s,sk,e|e⟩ <;> omega
  · rintro ⟨ik,im⟩
    exact ⟨i/3,by omega,by omega⟩

theorem periodic_card (k : ℕ) : (periodic k).card=2*k := by
  unfold periodic
  have dis : (↑(range k) : Set ℕ).PairwiseDisjoint (fun i=>pair (3*i+1)) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro p pa pb
    simp only [pair,mem_insert,mem_singleton] at pa pb
    omega
  rw [card_biUnion dis]
  simp [pair_card,Nat.mul_comm]

theorem periodic_valid {n k : ℕ} (bnd : 3*k<n) : ValidOutside n (periodic k) := by
  refine ⟨fun i hi=>((periodic_mem.mp hi).1).trans bnd,?_⟩
  intro i hi
  obtain ⟨ik,im⟩ := periodic_mem.mp hi
  by_cases h : i%3=1
  · refine ⟨⟨i+1,periodic_mem.mpr ⟨by omega,by omega⟩,Or.inl rfl⟩,
      i-1,by omega,?_ ,Or.inr (by omega)⟩
    rw [periodic_mem]
    omega
  · refine ⟨⟨i-1,periodic_mem.mpr ⟨by omega,by omega⟩,Or.inr (by omega)⟩,
      i+1,by omega,?_,Or.inl rfl⟩
    rw [periodic_mem]
    omega

def indexAbsent (S : Finset (Fin n)) : Finset ℕ := (univ\S).map Fin.valEmbedding

private theorem absent_mem {S : Finset (Fin n)} {v : Fin n} :
    v.val∈indexAbsent S ↔ v∉S := by
  unfold indexAbsent
  constructor
  · intro h
    obtain ⟨w,hw,eq⟩ := mem_map.mp h
    have ident : w=v := Fin.ext eq
    exact ident ▸ (mem_sdiff.mp hw).2
  · intro h
    exact mem_map.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem absent_card (S : Finset (Fin n)) : (indexAbsent S).card=n-S.card := by
  rw [indexAbsent,card_map,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem path_outside {S : Finset (Fin n)} (h : Restrained (pathGraph n) S) :
    ValidOutside n (indexAbsent S) := by
  have bound (i : ℕ) (hi : i∈indexAbsent S) : i<n := by
    obtain ⟨v,_,eq⟩ := mem_map.mp hi
    exact eq ▸ v.isLt
  refine ⟨bound,?_⟩
  intro i hi
  let v : Fin n := ⟨i,bound i hi⟩
  have vn : v∉S := absent_mem.mp hi
  obtain ⟨x,xo,xe⟩ := h.2 v vn
  obtain ⟨y,ys,ye⟩ := h.1 v vn
  exact ⟨⟨x.val,absent_mem.mpr xo,pathGraph_adj.mp xe⟩,
    y.val,y.isLt,fun ho=>absent_mem.mp ho ys,pathGraph_adj.mp ye⟩

theorem restrained_lower {S : Finset (Fin n)} (h : Restrained (pathGraph n) S) :
    n-2*((n-1)/3)≤S.card := by
  obtain ⟨eq,up⟩ := packing (path_outside h)
  rw [absent_card] at eq
  have sc : S.card≤n := (card_le_univ S).trans_eq (Fintype.card_fin n)
  omega

def selected (n : ℕ) (O : Finset ℕ) : Finset (Fin n) :=
  univ.filter (fun v=>v.val∉O)

private theorem selected_mem {O : Finset ℕ} {v : Fin n} :
    v∈selected n O ↔ v.val∉O := by simp [selected]

theorem restrained_selected {n : ℕ} {O : Finset ℕ} (h : ValidOutside n O) :
    Restrained (pathGraph n) (selected n O) := by
  have out (v : Fin n) (vn : v∉selected n O) : v.val∈O := not_not.mp (fun h=>vn (selected_mem.mpr h))
  constructor
  · intro v hv
    obtain ⟨j,jl,js,je⟩ := (h.2 _ (out v hv)).2
    let w : Fin n := ⟨j,jl⟩
    exact ⟨w,selected_mem.mpr js,pathGraph_adj.mpr je⟩
  · intro v hv
    obtain ⟨j,jo,je⟩ := (h.2 _ (out v hv)).1
    let w : Fin n := ⟨j,h.1 j jo⟩
    exact ⟨w,fun wm=>selected_mem.mp wm jo,pathGraph_adj.mpr je⟩

theorem selected_card {n : ℕ} {O : Finset ℕ} (cap : ∀ i∈O,i<n) :
    (selected n O).card=n-O.card := by
  have eq : indexAbsent (selected n O)=O := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,eq⟩ := mem_map.mp hi
      have z : v.val∈O := not_not.mp (fun z=>(mem_sdiff.mp hv).2 (selected_mem.mpr z))
      exact eq ▸ z
    · intro hi
      let v : Fin n := ⟨i,cap i hi⟩
      change v.val∈indexAbsent (selected n O)
      exact absent_mem.mpr (fun h=>((selected_mem (v:=v)).mp h) hi)
  have e := absent_card (selected n O)
  rw [eq] at e
  have sc : (selected n O).card≤n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

theorem restrained_path (n : ℕ) : restrainedNum (pathGraph n)=n-2*((n-1)/3) := by
  let k := (n-1)/3
  by_cases nz : n=0
  · subst n
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le ⟨∅,rfl,fun v _=>Fin.elim0 v,fun v _=>Fin.elim0 v⟩
  have h : ValidOutside n (periodic k) := periodic_valid (by dsimp [k]; omega)
  let S := selected n (periodic k)
  have sc : S.card=n-2*k := by rw [selected_card h.1,periodic_card]
  have setn : {j : ℕ | ∃ T : Finset (Fin n),T.card=j ∧ Restrained (pathGraph n) T}.Nonempty :=
    ⟨S.card,S,rfl,restrained_selected h⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨S,sc,restrained_selected h⟩
  · obtain ⟨T,card,prop⟩ := Nat.sInf_mem setn
    change T.card=restrainedNum (pathGraph n) at card
    rw [←card]
    exact restrained_lower prop

private theorem map_restrained {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H)
    {S : Finset V} (rs : Restrained G S) : Restrained H (S.map F.toEquiv.toEmbedding) := by
  have eq (a : V) : F a∈S.map F.toEquiv.toEmbedding ↔ a∈S := by
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := mem_map.mp h
      exact F.injective e ▸ hb
    · intro h
      exact mem_map.mpr ⟨a,h,rfl⟩
  constructor
  · intro x hx
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,bm,ab⟩ := rs.1 a (fun am=>hx ((eq a).mpr am))
    exact ⟨F b,(eq b).mpr bm,F.map_rel_iff.mpr ab⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,bm,ab⟩ := rs.2 a (fun am=>hx ((eq a).mpr am))
    exact ⟨F b,fun m=>bm ((eq b).mp m),F.map_rel_iff.mpr ab⟩

theorem restrained_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) : restrainedNum G=restrainedNum H := by
  unfold restrainedNum
  congr 1
  ext k
  constructor
  · rintro ⟨S,h,rs⟩
    exact ⟨S.map F.toEquiv.toEmbedding,(card_map _).trans h,map_restrained F rs⟩
  · rintro ⟨S,h,rs⟩
    exact ⟨S.map F.symm.toEquiv.toEmbedding,(card_map _).trans h,map_restrained F.symm rs⟩

/-- AutoGraphForge physical line 1847. -/
theorem row1847 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) : minimumMaximal G+1≤restrainedNum G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [PathMaximalSize.exact_value (by omega) F,←restrained_iso F,restrained_path]
  omega

#print axioms restrained_path
#print axioms row1847
end PathRestrainedExact
