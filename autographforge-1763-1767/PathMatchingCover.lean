import PathTotalDomination
import MatchingTotal

namespace ClawFreeTree
open Finset SimpleGraph
open scoped Sym2
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def matchingNumber := sSup {m : ℕ | ∃ M : MatchingTotal.Family V,
  M⊆MatchingTotal.edges G ∧ MatchingTotal.Matching M ∧ M.card=m}

def Covers (C : Finset V) : Prop := ∀ x y,G.Adj x y→x∈C∨y∈C
noncomputable def coverNumber := sInf {m : ℕ | ∃ C : Finset V, Covers G C ∧ C.card=m}

private def left {n : ℕ} (i : Fin (n/2)) : Fin n := ⟨2*i.val,by have h := i.isLt; omega⟩
private def right {n : ℕ} (i : Fin (n/2)) : Fin n := ⟨2*i.val+1,by have h := i.isLt; omega⟩

private theorem pair_adj {n : ℕ} (F : pathGraph n ≃g G) (i : Fin (n/2)) :
    G.Adj (F (left i)) (F (right i)) :=
  F.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))

private theorem block_of {n : ℕ} (F : pathGraph n ≃g G) {i : Fin (n/2)} {x : V}
    (h : x∈({F (left i),F (right i)} : Finset V)) : (F.symm x).val/2=i.val := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · rw [F.symm_apply_apply]
    change 2*i.val/2=i.val
    omega
  · rw [F.symm_apply_apply]
    change (2*i.val+1)/2=i.val
    omega

theorem path_matching_ge {n : ℕ} (F : pathGraph n ≃g G) : n/2≤matchingNumber G := by
  let pair (i : Fin (n/2)) : Finset V := {F (left i),F (right i)}
  have inj : Function.Injective pair := by
    intro i j eq
    have ha : F (left i)∈pair i := mem_insert_self _ _
    have a := block_of G F ha
    rw [eq] at ha
    have b := block_of G F ha
    exact Fin.ext (a.symm.trans b)
  let S := univ.map ⟨pair,inj⟩
  have sz : S.card=n/2 := by simp [S]
  have sub : S⊆MatchingTotal.edges G := by
    intro e em
    obtain ⟨i,_,rfl⟩ := mem_map.mp em
    exact mem_image.mpr ⟨s(F (left i),F (right i)),G.mem_edgeFinset.mpr (pair_adj G F i),Sym2.toFinset_mk_eq⟩
  have paired : MatchingTotal.Matching S := by
    intro e em f fm ne
    obtain ⟨i,_,rfl⟩ := mem_map.mp em
    obtain ⟨j,_,rfl⟩ := mem_map.mp fm
    apply Finset.disjoint_left.mpr
    intro w wi wj
    have a := block_of G F wi
    have b := block_of G F wj
    have eq : i=j := Fin.ext (a.symm.trans b)
    exact ne (congrArg pair eq)
  have bd : BddAbove {m : ℕ | ∃ M : MatchingTotal.Family V,
    M⊆MatchingTotal.edges G ∧ MatchingTotal.Matching M ∧ M.card=m} := by
    refine ⟨(MatchingTotal.edges G).card,?_⟩
    rintro m ⟨M,sub,_,rfl⟩
    exact card_le_card sub
  exact le_csSup bd ⟨S,sub,paired,sz⟩

theorem path_cover_ge {n : ℕ} (F : pathGraph n ≃g G) : n/2≤coverNumber G := by
  let T : Set ℕ := {m | ∃ C : Finset V,Covers G C ∧ C.card=m}
  have ex : T.Nonempty := ⟨_,univ,fun _ _ _=>Or.inl (mem_univ _),rfl⟩
  have eq : coverNumber G=sInf T := rfl
  obtain ⟨C,cover,card⟩ := Nat.sInf_mem ex
  have pick (i : Fin (n/2)) : ∃ w : V,w∈C ∧ w∈({F (left i),F (right i)} : Finset V) := by
    rcases cover _ _ (pair_adj G F i) with e|e
    · exact ⟨_,e,mem_insert_self _ _⟩
    · exact ⟨_,e,mem_insert_of_mem (mem_singleton_self _)⟩
  choose w wm wp using pick
  let f (i : Fin (n/2)) : C := ⟨w i,wm i⟩
  have inj : Function.Injective f := by
    intro i j eq
    have v : w i=w j := congrArg Subtype.val eq
    have a := block_of G F (wp i)
    have b := block_of G F (wp j)
    rw [v] at a
    exact Fin.ext (a.symm.trans b)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe,card,←eq] at le
  exact le

theorem normalized1766_1767 (n2 : 2≤Fintype.card V) (ht : G.IsTree) (hc : ClawFree G) :
    CompleteCycle.totalNumber G-1≤matchingNumber G ∧ CompleteCycle.totalNumber G-1≤coverNumber G := by
  obtain ⟨n,size,⟨F⟩⟩ := claw_free_tree_path G ht hc
  have nn : 2≤n+1 := by omega
  have h := total_le_half_plus_one G nn F
  have j := path_matching_ge G F
  have k := path_cover_ge G F
  omega

#print axioms normalized1766_1767
end ClawFreeTree
