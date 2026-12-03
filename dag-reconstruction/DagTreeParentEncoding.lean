import DagTreeParentOrdering
import DagSparseArcReconstruct
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagArcCount DagKelly
open DagTreeParentOrdering

namespace DagTreeParentEncoding
set_option linter.unusedSimpArgs false

def arcs (G : Graph n) : Finset (Fin n×Fin n) :=
  univ.filter (fun v=>v.1≠v.2 ∧ G v.1 v.2=true)

theorem arcs_card (G : Graph n) : ((arcs G).card:ℤ)=arcCount G univ := by
  let A := arcs G
  let E (v : Fin n) : Fin n ↪ Fin n×Fin n :=
    ⟨fun u=>(u,v),fun _ _ h=>congrArg Prod.fst h⟩
  have fiber (v : Fin n) :
      (A.filter (fun a=>a.2=v)).card=indeg G univ v := by
    have eq : A.filter (fun a=>a.2=v) =
        (univ.filter (fun u=>u≠v ∧ G u v=true)).map (E v) := by
      ext ⟨a,b⟩
      simp only [A,arcs,mem_filter,mem_univ,true_and,mem_map]
      constructor
      · rintro ⟨ab,h⟩
        subst b
        exact ⟨a,ab,rfl⟩
      · rintro ⟨u,ep,eq⟩
        change (u,v)=(a,b) at eq
        cases eq
        exact ⟨ep,rfl⟩
    rw [eq,card_map]
    rfl
  have sum := sum_card_fiberwise_eq_card_filter A (univ:Finset (Fin n)) (fun a=>a.2)
  simp only [mem_univ,filter_true,fiber] at sum
  unfold arcCount
  exact_mod_cast sum.symm

def arrow {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool) (v : Fin (n+1)) :
    Fin (n+1) × Fin (n+1) := if dir v then (p v,v) else (v,p v)

def treeArcs {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool) :
    Finset (Fin (n+1) × Fin (n+1)) :=
  (univ.erase 0).image (arrow p dir)

def treeCode {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool) :
    Graph (n+1) := fun a b=>decide ((a,b)∈treeArcs p dir)

private theorem arrow_max {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool)
    {v : Fin (n+1)} (lt : p v<v) : max (arrow p dir v).1 (arrow p dir v).2=v := by
  unfold arrow
  cases h : dir v <;> simp [h,lt.le]

theorem exact_tree_encoding {G : Graph (n+1)} (lp : Loopless G)
    (ear : EarlierNeighbor G) (count : arcCount G univ=n) :
    ∃ (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool),
      (∀ v≠0,p v<v) ∧ G=treeCode p dir := by
  classical
  have select (v : Fin (n+1)) : ∃ u,v≠0 → u<v ∧ (G u v=true ∨ G v u=true) := by
    by_cases v0 : v=0
    · exact ⟨v,fun h=>(h v0).elim⟩
    · obtain ⟨u,e⟩ := ear v v0
      exact ⟨u,fun _=>e⟩
  choose p hp using select
  let dir (v : Fin (n+1)) := G (p v) v
  have early (v : Fin (n+1)) (ne : v≠0) : p v<v := (hp v ne).1
  have sub : treeArcs p dir⊆arcs G := by
    intro e he
    obtain ⟨v,vm,rfl⟩ := mem_image.mp he
    have ne := (mem_erase.mp vm).1
    have vlt := early v ne
    obtain a|a := (hp v ne).2
    · have dd : dir v=true := a
      simp [arrow,arcs,dd,vlt.ne,a]
    · cases h : dir v <;> simp [arrow,arcs,h,vlt.ne,vlt.ne.symm,a,dir] at h ⊢
  have inj : Set.InjOn (arrow p dir) (↑(univ.erase 0 : Finset (Fin (n+1))) : Set (Fin (n+1))) := by
    intro a am b bm eq
    have al := early a (mem_erase.mp am).1
    have bl := early b (mem_erase.mp bm).1
    rw [←arrow_max p dir al,←arrow_max p dir bl,eq]
  have c1 : (treeArcs p dir).card=n := by
    unfold treeArcs
    rw [Finset.card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have c2 : (arcs G).card=n := by exact_mod_cast (arcs_card G).trans count
  have eq := eq_of_subset_of_card_le sub (by rw [c1,c2])
  refine ⟨p,dir,early,?_⟩
  funext a b
  unfold treeCode
  rw [eq]
  by_cases q : a=b
  · subst b
    simp [lp a,arcs]
  · cases e : G a b <;> simp [arcs,e,q]

private theorem rename_count (G : Graph n) (σ : Equiv.Perm (Fin n)) :
    arcCount (rename G σ) univ=arcCount G univ := by
  let e : (↑(univ : Finset (Fin n)) : Type) ≃ Fin n :=
    Equiv.subtypeUnivEquiv (fun _=>mem_univ _)
  let f := e.trans (σ.trans e.symm)
  exact arc_iso (⟨f,fun a b=>rfl⟩ :
    FIso (rename G σ) (univ : Finset (Fin n)) G univ)

theorem weak_tree_representation {G : Graph (n+1)} (lp : Loopless G)
    (co : WeakConnected G univ) (count : arcCount G univ=n) :
    ∃ (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool),
      (∀ v≠0,p v<v) ∧ Iso G (treeCode p dir) := by
  obtain ⟨σ,ear⟩ := weak_numbering co
  have lp' : Loopless (rename G σ) := fun v=>lp (σ v)
  obtain ⟨p,r,ear,eq⟩ := exact_tree_encoding lp' ear ((rename_count G σ).trans count)
  refine ⟨p,r,ear,σ.symm,fun a b=>?_⟩
  rw [←eq]
  simp [rename]

#print axioms weak_tree_representation
end DagTreeParentEncoding
