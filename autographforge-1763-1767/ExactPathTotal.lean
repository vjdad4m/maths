import PathTotalDomination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ClawFreeTree
open Finset SimpleGraph CompleteCycle
open scoped BigOperators
set_option linter.unusedSectionVars false

local instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem color_count (n t : ℕ) (ht : t≤1) :
    (univ.filter (fun x : Fin n=>x.val%2=t)).card=(n+1-t)/2 := by
  let C := (univ : Finset (Fin n)).filter (fun x=>x.val%2=t)
  let f (i : Fin ((n+1-t)/2)) : C := ⟨⟨2*i.val+t,by have h := i.isLt; omega⟩,
    mem_filter.mpr ⟨mem_univ _,by change (2*i.val+t)%2=t; omega⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have v : 2*i.val+t=2*j.val+t := congrArg (fun x : C=>x.val.val) eq
    exact Fin.ext (by omega)
  have surj : Function.Surjective f := by
    intro x
    have rem : x.val.val%2=t := (mem_filter.mp x.prop).2
    have h := x.val.isLt
    refine ⟨⟨x.val.val/2,by omega⟩,?_⟩
    apply Subtype.ext
    apply Fin.ext
    change 2*(x.val.val/2)+t=x.val.val
    omega
  have c := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  simpa only [Fintype.card_fin,Fintype.card_coe] using c.symm

private theorem neighbors_cap {n : ℕ} (w : Fin n) : (pathGraph n).degree w≤2 := by
  let A := (pathGraph n).neighborFinset w
  have sub : A.image Fin.val⊆({w.val-1,w.val+1} : Finset ℕ) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have j := pathGraph_adj.mp (((pathGraph n).mem_neighborFinset w x).mp hx)
    rw [mem_insert,mem_singleton]
    omega
  have h := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective] at h
  exact h.trans ((card_insert_le _ _).trans (by simp))

private theorem parity_cover {n : ℕ} (D : Finset (Fin n))
    (dom : TotalDominates (pathGraph n) D) (t : ℕ) (ht : t≤1) :
    (n+1-t)/2≤2*(D.filter fun x=>x.val%2=1-t).card := by
  let C := univ.filter fun x : Fin n=>x.val%2=t
  let U := D.filter fun x : Fin n=>x.val%2=1-t
  have sub : C⊆U.biUnion ((pathGraph n).neighborFinset ·) := by
    intro x hx
    have rem : x.val%2=t := (mem_filter.mp hx).2
    obtain ⟨w,wd,h⟩ := dom x
    have side := pathGraph_adj.mp h
    have other : w.val%2=1-t := by omega
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨wd,other⟩,
      ((pathGraph n).mem_neighborFinset w x).mpr h.symm⟩
  calc
    (n+1-t)/2 = C.card := (color_count n t ht).symm
    _ ≤ (U.biUnion ((pathGraph n).neighborFinset ·)).card := card_le_card sub
    _ ≤ ∑ w∈U,((pathGraph n).neighborFinset w).card := card_biUnion_le
    _ ≤ ∑ _w∈U,(2:ℕ) := sum_le_sum (fun w _=>neighbors_cap w)
    _ = 2*(D.filter fun x=>x.val%2=1-t).card := by simp [U,Nat.mul_comm]

theorem card_total_lower {n : ℕ} (D : Finset (Fin n))
    (dom : TotalDominates (pathGraph n) D) :
    n/2+(if n%4=0 then 0 else 1)≤D.card := by
  let A := D.filter fun x=>x.val%2=0
  let B := D.filter fun x=>x.val%2=1
  have ca : n/2≤2*A.card := by simpa [A] using parity_cover D dom 1 (by decide)
  have cb : (n+1)/2≤2*B.card := by simpa [B] using parity_cover D dom 0 (by decide)
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb=>by
    have zz := (mem_filter.mp ha).2
    have oo := (mem_filter.mp hb).2
    omega
  have eq : A∪B=D := by
    ext x
    by_cases h : x∈D
    · have zz : x.val%2=0 ∨ x.val%2=1 := by omega
      simp [A,B,h,zz]
    · simp [A,B,h]
  have cards : A.card+B.card=D.card := by rw [←card_union_of_disjoint dis,eq]
  split <;> omega

private theorem path_total_small_zero (n : ℕ) (hn : 2≤n) (z : n%4=0) :
    (pathTotal n).card≤n/2 := by
  have rem : (n-2)%4=2 := by omega
  let f (w : pathTotal n) : Fin (n/2) := ⟨2*(w.val.val/4)+(w.val.val%4-1),by
    have prop : (w.val.val%4=1 ∨ w.val.val%4=2) ∨ w.val.val=n-2 := (mem_filter.mp w.prop).2
    have lw := w.val.isLt
    omega⟩
  have inj : Function.Injective f := by
    intro a b eq
    have e : 2*(a.val.val/4)+(a.val.val%4-1)=2*(b.val.val/4)+(b.val.val%4-1) := congrArg Fin.val eq
    have h : (a.val.val%4=1 ∨ a.val.val%4=2) ∨ a.val.val=n-2 := (mem_filter.mp a.prop).2
    have h' : (b.val.val%4=1 ∨ b.val.val%4=2) ∨ b.val.val=n-2 := (mem_filter.mp b.prop).2
    exact Subtype.ext (Fin.ext (by omega))
  have c := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_fin] at c

theorem exact_path_total (n : ℕ) (hn : 2≤n) :
    totalNumber (pathGraph n)=n/2+(if n%4=0 then 0 else 1) := by
  have le : totalNumber (pathGraph n)≤(pathTotal n).card :=
    Nat.sInf_le ⟨pathTotal n,path_total_valid n hn,rfl⟩
  have small : (pathTotal n).card≤n/2+(if n%4=0 then 0 else 1) := by
    by_cases h : n%4=0
    · rw [if_pos h,Nat.add_zero]
      exact path_total_small_zero n hn h
    · rw [if_neg h]
      exact path_total_small n hn
  refine le_antisymm (le.trans small) ?_
  have non : {r : ℕ | ∃ D : Finset (Fin n),TotalDominates (pathGraph n) D ∧ D.card=r}.Nonempty :=
    ⟨_,pathTotal n,path_total_valid n hn,rfl⟩
  obtain ⟨D,dom,e⟩ := Nat.sInf_mem non
  change D.card=totalNumber (pathGraph n) at e
  rw [←e]
  exact card_total_lower D dom

private theorem transport_total {U Z : Type*} {S : SimpleGraph U} {T : SimpleGraph Z}
    (E : S ≃g T) (n : ℕ)
    (h : ∃ D : Finset U,TotalDominates S D ∧ D.card=n) :
    ∃ D : Finset Z,TotalDominates T D ∧ D.card=n := by
  obtain ⟨D,dom,c⟩ := h
  refine ⟨D.map E.toEquiv.toEmbedding,?_,by simpa using c⟩
  intro y
  obtain ⟨x,rfl⟩ := E.surjective y
  obtain ⟨w,hw,adj⟩ := dom x
  exact ⟨E w,mem_map.mpr ⟨w,hw,rfl⟩,E.map_rel_iff.mpr adj⟩

theorem total_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) :
    totalNumber H=totalNumber G := by
  unfold totalNumber
  congr 1
  ext n
  exact ⟨transport_total F.symm n,transport_total F n⟩

theorem exact_claw_free_tree_total {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tree : G.IsTree) (claw : ClawFree G) :
    totalNumber G=Fintype.card V/2+(if Fintype.card V%4=0 then 0 else 1) := by
  obtain ⟨n,size,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [total_iso F,←size]
  exact exact_path_total _ (by omega)

#print axioms exact_claw_free_tree_total
#print axioms exact_path_total
end ClawFreeTree
