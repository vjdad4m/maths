import CubicHubTreeMatching
import CubicHubTreeClique

namespace CubicHubTreeModel
open Finset SimpleGraph ClawFreeTree
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

noncomputable section
local instance (t : ℕ) : DecidableEq (V t) := Classical.decEq _

def coveredHubs {t : ℕ} (S : Finset (V t)) : Finset (Hub t) :=
  univ.filter (fun h=> (Sum.inl h : V t)∈S)

def uncoveredHubs {t : ℕ} (S : Finset (V t)) : Finset (Hub t) :=
  univ.filter (fun h=> (Sum.inl h : V t)∉S)

def active {t : ℕ} (S : Finset (V t)) : Finset (Fin t) :=
  univ.filter (fun i=>∃ p,tri i p∉S)

private theorem card_hub_partition {t : ℕ} (S : Finset (V t)) :
    (uncoveredHubs S).card+(coveredHubs S).card=2*t+1 := by
  classical
  have all : uncoveredHubs S∪coveredHubs S=univ := by
    ext h
    by_cases q : (Sum.inl h : V t)∈S <;> simp [uncoveredHubs,coveredHubs,q]
  have dis : Disjoint (uncoveredHubs S) (coveredHubs S) := by
    apply Finset.disjoint_left.mpr
    intro h a b
    exact (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [←card_union_of_disjoint dis,all,card_univ]
  simp [Hub,Fintype.card_sum]
  omega

private theorem card_v (t : ℕ) : Fintype.card (V t)=32*t+28 := by
  simp [V,Hub,Fintype.card_sum,Fintype.card_prod,leaves_card]
  omega

private theorem active_budget {t : ℕ} (ht : 0<t) {S : Finset (V t)} (h : Covers (G t) S) :
    (active S).card≤3*(coveredHubs S).card := by
  classical
  have e (c : active S) : ∃ p,tri c.val p∉S := (mem_filter.mp c.prop).2
  choose port free using e
  let R := (coveredHubs S).biUnion (fun x=>(G t).neighborFinset (.inl x))
  let embed (c : active S) : R := ⟨tri c.val (port c),by
    let r := triHub c.val (port c)
    have edge : (G t).Adj (.inl r) (tri c.val (port c)) := rfl
    have mem : (Sum.inl r : V t)∈S := (h _ _ edge).resolve_right (free c)
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,mem⟩,((G t).mem_neighborFinset _ _).mpr edge⟩⟩
  have inj : Function.Injective embed := by
    intro a b eq
    have val : tri a.val (port a)=tri b.val (port b) := congrArg Subtype.val eq
    exact Subtype.ext ((Sum.inl.inj (Sum.inr.inj val)) |> fun h=>congrArg Prod.fst h)
  have x := Fintype.card_le_of_injective embed inj
  rw [Fintype.card_coe,Fintype.card_coe] at x
  have l := card_biUnion_le (s:=coveredHubs S) (t:=fun i=>(G t).neighborFinset (.inl i))
  simp_rw [card_neighborFinset_eq_degree,hub_degree_three ht,sum_const,Nat.nsmul_eq_mul] at l
  exact x.trans (l.trans (by omega))

private def capTag (p : Fin 9) : Fin 3 := ⟨p.val/3,by have := p.isLt; omega⟩

private theorem outside_budget {t : ℕ} {S : Finset (V t)} (h : Covers (G t) S) :
    ((univ : Finset (V t))\S).card≤
      (uncoveredHubs S).card+(active S).card+3*Fintype.card (Leaf t) := by
  classical
  let W := (univ : Finset (V t))\S
  let dest := uncoveredHubs S ⊕ ((active S) ⊕ (Leaf t × Fin 3))
  let f : W→dest := fun ⟨w,free⟩=>
    match w with
    | .inl hub => .inl ⟨hub,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp free).2⟩⟩
    | .inr (.inl (c,p)) => .inr (.inl ⟨c,mem_filter.mpr ⟨mem_univ _,p,(mem_sdiff.mp free).2⟩⟩)
    | .inr (.inr (c,p)) => .inr (.inr (c,capTag p))
  have inj : Function.Injective f := by
    rintro ⟨a,ah⟩ ⟨b,bh⟩ e
    apply Subtype.ext
    rcases a with a|⟨a,p⟩|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩|⟨b,q⟩
    all_goals dsimp only [f] at e
    · have q := congrArg (fun x : uncoveredHubs S=>x.val) (Sum.inl.inj e)
      exact congrArg Sum.inl q
    · cases e
    · cases e
    · cases e
    · have blockEq := congrArg (fun x : active S=>x.val) (Sum.inl.inj (Sum.inr.inj e))
      change a=b at blockEq
      subst b
      by_cases pq : p=q
      · subst q; rfl
      · exact ((h _ _ (inner_tri a pq)).elim ((mem_sdiff.mp ah).2) ((mem_sdiff.mp bh).2)).elim
    · have ne := Sum.inr.inj e
      cases ne
    · cases e
    · have ne := Sum.inr.inj e
      cases ne
    · have z := Sum.inr.inj (Sum.inr.inj e)
      have e0 := congrArg Prod.fst z
      change a=b at e0
      have e1 := congrArg Prod.snd z
      change capTag p=capTag q at e1
      subst b
      by_cases pq : p=q
      · subst q; rfl
      · have same : p.val/3=q.val/3 := congrArg Fin.val e1
        have v : (G t).Adj (leaf a p) (leaf a q) := ⟨rfl,pq,.inl same⟩
        exact ((h _ _ v).elim ((mem_sdiff.mp ah).2) ((mem_sdiff.mp bh).2)).elim
  have z := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at z
  change W.card≤Fintype.card (uncoveredHubs S ⊕ (active S ⊕ (Leaf t × Fin 3))) at z
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,
    Fintype.card_prod,Fintype.card_fin] at z
  change W.card≤_
  omega

theorem cover_bound (t : ℕ) (ht : 0<t) : 61*t+54≤3*coverNumber (G t) := by
  classical
  let A : Set ℕ := {k|∃ S : Finset (V t),Covers (G t) S ∧ S.card=k}
  have h : A.Nonempty := ⟨_,univ,fun a _ _=>.inl (mem_univ a),rfl⟩
  obtain ⟨S,c,s⟩ := Nat.sInf_mem h
  change S.card=coverNumber (G t) at s
  have u := outside_budget c
  have v := active_budget ht c
  have z := card_hub_partition S
  have w := card_sdiff_add_card_eq_card (subset_univ S)
  have ac := card_le_univ (active S)
  rw [Fintype.card_fin] at ac
  rw [leaves_card] at u
  rw [card_univ,card_v,s] at w
  omega

theorem unbounded_gap (t : ℕ) (ht : 0<t) :
    (G t).Connected ∧ (G t).CliqueFree 4 ∧ (∀ v,(G t).degree v=3) ∧
      4*matchingNumber (G t)+t+2≤3*coverNumber (G t) := by
  refine ⟨connected t,k4free t,cubic ht,?_⟩
  have a := cover_bound t ht
  have b := matching_bound t
  omega

#print axioms unbounded_gap
end
end CubicHubTreeModel
