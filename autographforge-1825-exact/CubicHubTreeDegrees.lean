import CubicHubTreeModel
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CubicHubTreeModel
open Finset SimpleGraph
open private cap_degrees local_symm from CubicHubTreeModel
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def exposure {t : ℕ} : V t→Option (Hub t)
  | .inl _ => none
  | .inr (.inl (c,p)) => some (triHub c p)
  | .inr (.inr (c,p)) => if p=2 then some (leafHub c) else none

theorem hub_adj_iff {t : ℕ} (h : Hub t) (v : V t) :
    (G t).Adj (.inl h) v ↔ exposure v=some h := by
  rcases v with h'|⟨c,p⟩|⟨c,p⟩
  · simp [G,adj,exposure]
  · simp [G,adj,exposure,eq_comm]
  · by_cases e : p=2 <;> simp [G,adj,exposure,e,eq_comm]

private theorem hub_degree {t : ℕ} (h : Hub t) :
    (G t).degree (.inl h)=((univ : Finset (V t)).filter (fun v=>exposure v=some h)).card := by
  rw [←card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [mem_neighborFinset,mem_filter,mem_univ,true_and,hub_adj_iff]

private def marked {t : ℕ} : Finset (V t) :=
  univ.filter (fun v=>exposure v≠none)

private def markedEquiv (t : ℕ) : marked (t:=t) ≃ (Fin t×Fin 3) ⊕ Leaf t where
  toFun v := match h : v.val with
    | .inl r => False.elim (by
          have p := (mem_filter.mp v.prop).2
          rw [h] at p
          exact p rfl)
    | .inr (.inl p) => .inl p
    | .inr (.inr (c,_)) => .inr c
  invFun
    | .inl (c,p) => ⟨tri c p,mem_filter.mpr ⟨mem_univ _,by simp [tri,exposure]⟩⟩
    | .inr c => ⟨leaf c 2,mem_filter.mpr ⟨mem_univ _,by simp [leaf,exposure]⟩⟩
  left_inv := by
    rintro ⟨v,g⟩
    rcases v with h|⟨c,p⟩|⟨c,p⟩
    · exact ((mem_filter.mp g).2 rfl).elim
    · rfl
    · have e : p=2 := by
        by_contra pe
        exact (mem_filter.mp g).2 (by simp [exposure,pe])
      subst p
      rfl
  right_inv := by rintro (⟨c,p⟩|c) <;> rfl

private theorem sum_hub_degree (t : ℕ) :
    (∑ x : Hub t,(G t).degree (.inl x))=3*Fintype.card (Hub t) := by
  simp_rw [hub_degree]
  let someEmb : Hub t↪Option (Hub t) := ⟨some,fun _ _ h=>Option.some.inj h⟩
  let T := (univ : Finset (Hub t)).map someEmb
  have eq : (∑ x : Hub t,((univ : Finset (V t)).filter (fun v=>exposure v=some x)).card)=
      ∑ o∈T,((univ : Finset (V t)).filter (fun v=>exposure v=o)).card := by
    rw [show T=univ.map someEmb from rfl,sum_map]
    rfl
  rw [eq,sum_card_fiberwise_eq_card_filter]
  have px (v : V t) : exposure v∈T ↔ exposure v≠none := by
    cases e : exposure v with
    | none =>
      constructor
      · intro h
        obtain ⟨x,_,z⟩ := mem_map.mp h
        change some x=none at z
        cases z
      · intro h
        exact (h rfl).elim
    | some x =>
      exact ⟨fun _=>Option.some_ne_none _,fun _=>mem_map.mpr ⟨x,mem_univ _,rfl⟩⟩
  simp_rw [px]
  change (marked (t:=t)).card=_
  rw [←Fintype.card_coe,Fintype.card_congr (markedEquiv t)]
  simp [Hub,Leaf,Fintype.card_sum,Fintype.card_prod]
  omega

private theorem three_neighbors {t : ℕ} {x a b c : V t}
    (ra : (G t).Adj x a) (rb : (G t).Adj x b) (rc : (G t).Adj x c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : 3≤(G t).degree x := by
  rw [←card_neighborFinset_eq_degree]
  exact two_lt_card_iff.mpr ⟨a,b,c,((G t).mem_neighborFinset _ _).mpr ra,
    ((G t).mem_neighborFinset _ _).mpr rb,((G t).mem_neighborFinset _ _).mpr rc,ab,ac,bc⟩

private theorem hub_lower {t : ℕ} (ht : 0<t) (h : Hub t) : 3≤(G t).degree (.inl h) := by
  rcases h with i|j
  · let d : Leaf t := .inl (.inl i)
    have ld : (G t).Adj (spine i) (leaf d 2) := ⟨rfl,rfl⟩
    by_cases z : i.val=0
    · have eq : i=0 := Fin.ext z
      subst i
      let u : Fin t := ⟨0,ht⟩
      have s : (G t).Adj (spine (0:Fin (t+1))) (tri u 0) := spine_arc_left u
      have l : (G t).Adj (spine (0:Fin (t+1))) (leaf (.inl (.inr false)) 2) := ⟨rfl,rfl⟩
      exact three_neighbors ld s l (by simp [leaf,tri]) (by simp [leaf,d]) (by simp [tri,leaf])
    by_cases e : i.val=t
    · have eq : i=Fin.last t := Fin.ext e
      subst i
      let u : Fin t := ⟨t-1,by omega⟩
      have uL : u.succ=Fin.last t := Fin.ext (by change t-1+1=t; omega)
      have s := (spine_arc_right u).symm
      rw [uL] at s
      have l : (G t).Adj (spine (Fin.last t)) (leaf (.inl (.inr true)) 2) := ⟨rfl,rfl⟩
      exact three_neighbors ld s l (by simp [leaf,tri]) (by simp [leaf,d]) (by simp [tri,leaf])
    · let u : Fin t := ⟨i.val,by have := i.isLt; omega⟩
      let v : Fin t := ⟨i.val-1,by have := i.isLt; omega⟩
      have uL : u.castSucc=i := Fin.ext rfl
      have vL : v.succ=i := Fin.ext (by dsimp [v]; omega)
      have s := spine_arc_left u
      have r := (spine_arc_right v).symm
      rw [uL] at s
      rw [vL] at r
      exact three_neighbors ld s r (by simp [leaf,tri]) (by simp [leaf,tri]) (by simp [tri])
  · have a : (G t).Adj (pendant j) (tri j 2) := by
      change (Sum.inr j : Hub t)=triHub j 2
      simp [triHub]
    have b : (G t).Adj (pendant j) (leaf (.inr (j,false)) 2) := ⟨rfl,rfl⟩
    have c : (G t).Adj (pendant j) (leaf (.inr (j,true)) 2) := ⟨rfl,rfl⟩
    exact three_neighbors a b c (by simp [tri,leaf]) (by simp [tri,leaf]) (by simp [leaf])

theorem hub_degree_three {t : ℕ} (ht : 0<t) (h : Hub t) :
    (G t).degree (.inl h)=3 := by
  have a := hub_lower ht h
  by_contra! b
  have p : 3<(G t).degree (.inl h) := by omega
  have tt : (∑ _i : Hub t,(3:ℕ)) < ∑ i : Hub t,(G t).degree (.inl i) :=
    sum_lt_sum (fun i _=>hub_lower ht i) ⟨h,mem_univ _,p⟩
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,Nat.mul_comm,sum_hub_degree] at tt
  omega

def leafEmbed {t : ℕ} (c : Leaf t) : Fin 9↪V t :=
  ⟨leaf c,fun _ _ e=>by simpa only [leaf,Sum.inr.injEq,Prod.mk.injEq,true_and] using e⟩

def triEmbed {t : ℕ} (c : Fin t) : Fin 3↪V t :=
  ⟨tri c,fun _ _ e=>by simpa only [tri,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and] using e⟩

theorem tri_degree_three {t : ℕ} (c : Fin t) (p : Fin 3) : (G t).degree (tri c p)=3 := by
  classical
  let L := ((univ : Finset (Fin 3)).erase p).map (triEmbed c)
  let h : V t := .inl (triHub c p)
  have hit (v : V t) : v∈L ↔ ∃ x : Fin 3,x≠p ∧ tri c x=v := by
    rw [mem_map]
    change (∃ x : Fin 3,x∈univ.erase p ∧ tri c x=v) ↔ _
    simp only [mem_erase,mem_univ,and_true]
  have e : (G t).neighborFinset (tri c p)=insert h L := by
    ext v
    rw [mem_neighborFinset,mem_insert,hit]
    rcases v with r|⟨r,q⟩|⟨r,q⟩
    · simp [G,adj,tri,h]
    · simp [G,adj,tri,h,eq_comm,and_comm]
    · simp [G,adj,tri,h]
  have m : h∉L := by rw [hit]; simp [h,tri]
  rw [←card_neighborFinset_eq_degree,e,card_insert_of_notMem m]
  simp [L]

theorem leaf_degree_three {t : ℕ} (c : Leaf t) (p : Fin 9) : (G t).degree (leaf c p)=3 := by
  classical
  let L := (cap.neighborFinset p).map (leafEmbed c)
  let h : V t := .inl (leafHub c)
  have hit (v : V t) : v∈L ↔ ∃ x : Fin 9,localAdj p x ∧ leaf c x=v := by
    rw [mem_map]
    change (∃ x : Fin 9,x∈cap.neighborFinset p ∧ leaf c x=v) ↔ _
    simp only [mem_neighborFinset]
    rfl
  have e : (G t).neighborFinset (leaf c p)=if p=2 then insert h L else L := by
    ext v
    rw [mem_neighborFinset]
    by_cases z : p=2
    · rw [if_pos z,mem_insert,hit]
      rcases v with r|⟨r,q⟩|⟨r,q⟩ <;> simp [G,adj,leaf,h,z,eq_comm,and_comm]
    · rw [if_neg z,hit]
      rcases v with r|⟨r,q⟩|⟨r,q⟩ <;> simp [G,adj,leaf,h,z,eq_comm,and_comm]
  have m : h∉L := by rw [hit]; simp [h,leaf]
  have d : L.card=if p=2 then 2 else 3 := by
    rw [show L.card=(cap.neighborFinset p).card by simp [L],card_neighborFinset_eq_degree,cap_degrees]
  rw [←card_neighborFinset_eq_degree,e]
  by_cases z : p=2
  · rw [if_pos z,card_insert_of_notMem m,d,if_pos z]
  · rw [if_neg z,d,if_neg z]

theorem cubic {t : ℕ} (ht : 0<t) (v : V t) : (G t).degree v=3 := by
  rcases v with h|⟨c,p⟩|⟨c,p⟩
  · exact hub_degree_three ht h
  · exact tri_degree_three c p
  · exact leaf_degree_three c p

#print axioms cubic
end CubicHubTreeModel
