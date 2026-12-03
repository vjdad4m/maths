import ExactPathMatchingCover

open Finset SimpleGraph
open scoped Sym2 BigOperators
open private neighbors_cap from ExactPathTotal

namespace DoubleStarSpine
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

abbrev Spine (k : ℕ) := Fin (4*k)
abbrev Leaf (k : ℕ) := Fin k × Bool
abbrev V (k : ℕ) := Spine k ⊕ Leaf k

def attach {k : ℕ} (x : Leaf k) : Spine k :=
  ⟨4*x.1.val+(if x.2 then 2 else 1),by have := x.1.isLt; split <;> omega⟩

def G (k : ℕ) : SimpleGraph (V k) where
  Adj s t := match s,t with
    | .inl a,.inl b => (pathGraph (4*k)).Adj a b
    | .inl a,.inr b => a=attach b
    | .inr a,.inl b => b=attach a
    | .inr _,.inr _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro a h; cases a <;> first | exact h | exact h.ne rfl⟩

instance (k : ℕ) : DecidableRel (G k).Adj := by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => exact decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm
    | inr b => change Decidable (a=attach b); infer_instance
  | inr a =>
    cases b with
    | inl b => change Decidable (b=attach a); infer_instance
    | inr b => change Decidable False; infer_instance

theorem attach_inj (k : ℕ) : Function.Injective (@attach k) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e := congrArg Fin.val h
  change 4*i.val+(if b then 2 else 1)=4*j.val+(if c then 2 else 1) at e
  cases b <;> cases c <;> simp at e ⊢ <;> omega

private theorem side_bridge {k : ℕ} {x y : V k} (side : V k→Prop)
    (xs : side x) (yn : ¬side y)
    (cross : ∀ a b,(G k).Adj a b → side a → ¬side b → s(a,b)=s(x,y)) :
    (G k).IsBridge s(x,y) := by
  apply isBridge_iff.mpr
  intro p
  let H := (G k).deleteEdges {s(x,y)}
  have stay {a b : V k} (w : H.Walk a b) (as : side a) : side b := by
    induction w with
    | nil => exact as
    | @cons a b c e _ ih =>
      apply ih
      by_contra z
      have he := deleteEdges_adj.mp e
      exact he.2 (by rw [cross a b he.1 as z]; exact Set.mem_singleton _)
  exact yn (stay p.some xs)

def rank {k : ℕ} : V k→ℕ
  | .inl x => x.val
  | .inr x => (attach x).val

theorem spine_bridge {k : ℕ} {a b : Spine k} (e : a.val+1=b.val) :
    (G k).IsBridge s((.inl a : V k),.inl b) := by
  apply side_bridge (fun v=>rank v≤a.val) (by simp [rank]) (by simp [rank,←e])
  intro x y ad xx yy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have st : x.val+1=y.val ∨ y.val+1=x.val := pathGraph_adj.mp ad
      have wx : x.val≤a.val := xx
      have wy : ¬y.val≤a.val := yy
      have ne1 : x=a := Fin.ext (by omega)
      have ne2 : y=b := Fin.ext (by omega)
      rw [ne1,ne2]
    | inr y =>
      have eq : x=attach y := ad
      change x.val≤a.val at xx
      change ¬(attach y).val≤a.val at yy
      exact False.elim (yy (eq ▸ xx))
  | inr x =>
    cases y with
    | inl y =>
      have eq : y=attach x := ad
      change (attach x).val≤a.val at xx
      change ¬y.val≤a.val at yy
      exact False.elim (yy (eq.symm ▸ xx))
    | inr y => exact False.elim ad

theorem leaf_bridge {k : ℕ} (a : Leaf k) :
    (G k).IsBridge s((.inr a : V k),.inl (attach a)) := by
  apply side_bridge (fun v=>v=Sum.inr a) rfl (by simp)
  intro x y ad xx _
  subst x
  cases y with
  | inl y =>
    have eq : y=attach a := ad
    rw [eq]
  | inr y => exact False.elim ad

theorem acyclic (k : ℕ) : (G k).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b e
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rcases pathGraph_adj.mp e with ab|ba
      · exact spine_bridge ab
      · rw [Sym2.eq_swap]
        exact spine_bridge ba
    | inr b =>
      have h : a=attach b := e
      subst a
      rw [Sym2.eq_swap]
      exact leaf_bridge b
  | inr a =>
    cases b with
    | inl b =>
      have h : b=attach a := e
      subst b
      exact leaf_bridge a
    | inr b => exact False.elim e

theorem connected (k : ℕ) (hk : 0<k) : (G k).Connected := by
  let r : Spine k := ⟨0,by omega⟩
  let _ : Nonempty (V k) := ⟨Sum.inl r⟩
  let inc : pathGraph (4*k) →g G k := ⟨Sum.inl,fun e=>e⟩
  have reach (v : V k) : (G k).Reachable (.inl r) v := by
    cases v with
    | inl a => exact ((pathGraph_preconnected (4*k)) r a).map inc
    | inr a =>
      have edge : (G k).Adj (.inl (attach a)) (.inr a) := rfl
      exact (((pathGraph_preconnected (4*k)) r (attach a)).map inc).trans edge.reachable
  exact ⟨fun a b=>(reach a).symm.trans (reach b)⟩

theorem tree (k : ℕ) (hk : 0<k) : (G k).IsTree := ⟨connected k hk,acyclic k⟩

theorem leaf_deg (k : ℕ) (a : Leaf k) : (G k).degree (.inr a)=1 := by
  rw [←card_neighborFinset_eq_degree]
  have eq : (G k).neighborFinset (.inr a)={.inl (attach a)} := by
    ext v
    rw [mem_neighborFinset,mem_singleton]
    cases v <;> simp [G]
  rw [eq,card_singleton]

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun a b=>
  decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem subcubic (k : ℕ) (a : V k) : (G k).degree a≤3 := by
  cases a with
  | inr a => rw [leaf_deg]; decide
  | inl a =>
    let S : Finset (V k) := ((pathGraph (4*k)).neighborFinset a).map Function.Embedding.inl
    let A : Finset (Leaf k) := univ.filter (fun b=>attach b=a)
    let T : Finset (V k) := A.map Function.Embedding.inr
    have sub : (G k).neighborFinset (.inl a)⊆S∪T := by
      intro v hv
      have adj := ((G k).mem_neighborFinset _ _).mp hv
      cases v with
      | inl b =>
        exact mem_union_left _ (mem_map.mpr ⟨b,((pathGraph _).mem_neighborFinset _ _).mpr adj,rfl⟩)
      | inr b =>
        have e : a=attach b := adj
        exact mem_union_right _ (mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e.symm⟩,rfl⟩)
    have one : A.card≤1 := by
      by_contra! h
      obtain ⟨i,im,j,jm,ij⟩ := one_lt_card.mp h
      exact ij (attach_inj k (((mem_filter.mp im).2).trans ((mem_filter.mp jm).2).symm))
    have sb : S.card≤2 := by
      rw [card_map,card_neighborFinset_eq_degree]
      exact neighbors_cap a
    have tb : T.card≤1 := by rwa [card_map]
    rw [←card_neighborFinset_eq_degree]
    exact (card_le_card sub).trans ((card_union_le S T).trans (by omega))

theorem order (k : ℕ) : Fintype.card (V k)=6*k := by
  simp [Fintype.card_sum,Fintype.card_prod]
  omega

#print axioms tree
#print axioms subcubic
end DoubleStarSpine
