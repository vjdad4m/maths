import EulerianDiameter

namespace EulerianDiameter.SquareChain
open SimpleGraph Finset
set_option linter.unusedSimpArgs false

abbrev V (t : ℕ) := Fin (t+1) ⊕ (Fin t × Bool)
abbrev spine {t : ℕ} (a : Fin (t+1)) : V t := .inl a
abbrev branch {t : ℕ} (j : Fin t) (b : Bool) : V t := .inr (j,b)
def incident (a : Fin (t+1)) (j : Fin t) : Prop := a.val=j.val ∨ a.val=j.val+1
instance (a : Fin (t+1)) (j : Fin t) : Decidable (incident a j) := by unfold incident; infer_instance

def E : V t→V t→Prop
  | .inl a,.inr (j,_)=>incident a j
  | .inr (j,_),.inl a=>incident a j
  | _,_=>False

instance (a b : V t) : Decidable (E a b) := by
  cases a <;> cases b <;> (try rename_i x y; cases x) <;> (try rename_i u v; cases v) <;>
    (first | exact isFalse id | exact inferInstanceAs (Decidable (incident _ _)))

def graph (t : ℕ) : SimpleGraph (V t) where
  Adj := E
  loopless := ⟨fun a=>by cases a <;> exact id⟩
  symm := ⟨fun a b=>by cases a <;> cases b <;> exact id⟩

instance (t : ℕ) : DecidableRel (graph t).Adj := fun a b=>inferInstanceAs (Decidable (E a b))

private def incMap (t : ℕ) : (Fin t × Bool) ↪ V t := ⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩

private theorem spine_neighbors (a : Fin (t+1)) :
    (graph t).neighborFinset (spine a)=
      (((univ : Finset (Fin t)).filter (incident a)).product (univ : Finset Bool)).map (incMap t) := by
  ext v
  rw [mem_neighborFinset]
  cases v with
  | inl v =>
    simp [mem_neighborFinset,graph,E,incMap]
  | inr v =>
    rcases v with ⟨j,b⟩
    rw [mem_map]
    change incident a j ↔ ∃ z, z∈_ ∧ incMap t z=Sum.inr (j,b)
    constructor
    · intro h
      exact ⟨(j,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,rfl⟩
    · rintro ⟨z,hz,eq⟩
      change Sum.inr z=(Sum.inr (j,b):V t) at eq
      obtain rfl := Sum.inr.inj eq
      exact (mem_filter.mp (mem_product.mp hz).1).2

private theorem branch_neighbors (j : Fin t) (b : Bool) :
    (graph t).neighborFinset (branch j b)={spine j.castSucc,spine j.succ} := by
  ext v
  rw [mem_neighborFinset]
  cases v with
  | inl a =>
    simp only [mem_neighborFinset,graph,E,mem_insert,mem_singleton,Sum.inl.injEq,incident]
    change (a.val=j.castSucc.val ∨ a.val=j.succ.val) ↔ a=j.castSucc ∨ a=j.succ
    simp only [Fin.ext_iff]
  | inr a =>
    simp only [mem_neighborFinset,graph,E,mem_insert,mem_singleton,reduceCtorEq,or_self]

theorem even_degree (t : ℕ) (v : V t) : Even ((graph t).degree v) := by
  rw [←card_neighborFinset_eq_degree]
  cases v with
  | inl a =>
    rw [spine_neighbors,card_map]
    have h := Finset.card_product ((univ : Finset (Fin t)).filter (incident a)) (univ : Finset Bool)
    change ((univ.filter (incident a)).product (univ : Finset Bool)).card=_ at h
    have HB : (univ : Finset Bool).card=2 := by decide
    rw [h,HB]
    exact ⟨(univ.filter (incident a)).card,by omega⟩
  | inr a =>
    rcases a with ⟨j,b⟩
    rw [branch_neighbors,card_insert_of_notMem]
    · simp
    · simp only [mem_singleton,Sum.inl.injEq]
      intro e
      have q := congrArg Fin.val e
      change j.val=j.val+1 at q
      omega

private theorem adjacent_left (j : Fin t) (b : Bool) :
    (graph t).Adj (spine j.castSucc) (branch j b) := Or.inl rfl
private theorem adjacent_right (j : Fin t) (b : Bool) :
    (graph t).Adj (spine j.succ) (branch j b) := Or.inr rfl

private theorem reach_zero (a : Fin (t+1)) :
    (graph t).Reachable (spine a) (spine 0) := by
  by_cases z : a=0
  · subst a
    exact .rfl
  · have p : 0<a.val := by by_contra! h; exact z (Fin.ext (by change a.val=0; omega))
    let j : Fin t := ⟨a.val-1,by have := a.isLt; omega⟩
    have e : j.succ=a := Fin.ext (by change a.val-1+1=a.val; omega)
    rw [←e]
    exact (adjacent_right j false).reachable.trans
      ((adjacent_left j false).symm.reachable.trans (reach_zero j.castSucc))
termination_by a.val
decreasing_by change a.val-1<a.val; omega

private theorem all_reach_zero (v : V t) : (graph t).Reachable v (spine 0) := by
  cases v with
  | inl a => exact reach_zero a
  | inr a =>
    rcases a with ⟨j,b⟩
    exact (adjacent_left j b).symm.reachable.trans (reach_zero j.castSucc)

theorem connected (t : ℕ) : (graph t).Connected :=
  ⟨fun a b=>(all_reach_zero a).trans (all_reach_zero b).symm⟩

private def coord : V t→ℕ
  | .inl a=>2*a.val
  | .inr (j,_)=>2*j.val+1

private theorem edge_coord {a b : V t} (h : (graph t).Adj a b) :
    coord b≤coord a+1 := by
  cases a <;> cases b <;> simp only [graph,E,coord,incident] at h ⊢ <;> omega

private theorem walk_coord {a b : V t} (w : (graph t).Walk a b) :
    coord b≤coord a+w.length := by
  induction w with
  | nil => simp
  | cons e _ ih =>
    have h := edge_coord e
    simp only [Walk.length_cons]
    omega

theorem order (t : ℕ) : Fintype.card (V t)=3*t+1 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
  omega

theorem diameter (t : ℕ) : (graph t).diam=2*t := by
  have K := row5253 (graph t) (connected t) (even_degree t)
  rw [order] at K
  let a : V t := spine 0
  let b : V t := spine (Fin.last t)
  obtain ⟨w,wd⟩ := ((connected t) a b).exists_walk_length_eq_dist
  have h := walk_coord w
  change 2*t≤0+w.length at h
  have l := (graph t).dist_le_diam (connected_iff_ediam_ne_top.mp (connected t)) (u:=a) (v:=b)
  omega

#print axioms even_degree
#print axioms diameter
end EulerianDiameter.SquareChain
