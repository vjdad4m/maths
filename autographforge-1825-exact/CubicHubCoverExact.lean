import CubicHubTreeCover
import CubicHubMatchingExact
import ExactPathTotal
import Mathlib.Tactic.Linarith

namespace CubicHubTreeModel
open Finset SimpleGraph ClawFreeTree
open private outside_budget card_hub_partition card_v from CubicHubTreeCover
open scoped BigOperators
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

noncomputable section
local instance (t : ℕ) : DecidableEq (V t) := Classical.decEq _

private def portBit (p : Fin 3) : Bool := decide (p=0)

private theorem connector_key {t : ℕ} (c d : Fin t) (p q : Fin 3)
    (e : triHub c p=triHub d q) (k : portBit p=portBit q) : c=d := by
  fin_cases p <;> fin_cases q <;> simp [triHub,portBit] at e k ⊢
  all_goals exact e

private theorem active_budget_two {t : ℕ} {S : Finset (V t)} (cov : Covers (G t) S) :
    (active S).card≤2*(coveredHubs S).card := by
  classical
  have sel (i : active S) : ∃ p,tri i.val p∉S := (mem_filter.mp i.prop).2
  choose port free using sel
  let f (i : active S) : coveredHubs S × Bool :=
    ⟨⟨triHub i.val (port i),mem_filter.mpr ⟨mem_univ _,
      (cov _ _ (show (G t).Adj (.inl (triHub i.val (port i))) (tri i.val (port i)) from rfl)).resolve_right (free i)⟩⟩,
      portBit (port i)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have e := congrArg (fun p : coveredHubs S × Bool=>p.1.val) eq
    have k := congrArg Prod.snd eq
    exact Subtype.ext (connector_key _ _ _ _ e k)
  have c := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm] at c

private theorem cover_lower (t : ℕ) : 20*t+18+(t+1)/2≤coverNumber (G t) := by
  classical
  let A : Set ℕ := {k|∃ S : Finset (V t),Covers (G t) S ∧ S.card=k}
  have h : A.Nonempty := ⟨_,univ,fun a _ _=>.inl (mem_univ a),rfl⟩
  obtain ⟨S,c,s⟩ := Nat.sInf_mem h
  change S.card=coverNumber (G t) at s
  have u := outside_budget c
  have v := active_budget_two c
  have z := card_hub_partition S
  have w := card_sdiff_add_card_eq_card (subset_univ S)
  have ac := card_le_univ (active S)
  rw [Fintype.card_fin] at ac
  rw [leaves_card] at u
  rw [card_univ,card_v,s] at w
  omega

private def oddHub (t : ℕ) : Finset (Fin (t+1)) := univ.filter fun h=>h.val%2=1
private def capKeep : Finset (Fin 9) := univ\{0,4,8}

private def omitted {t : ℕ} (c : Fin t) : Fin 3 := if c.val%2=0 then 1 else 0
private def keepPort {t : ℕ} (c : Fin t) (p : Fin 2) : Fin 3 :=
  if p=0 then (if c.val%2=0 then 0 else 1) else 2

private theorem keep_inj {t : ℕ} (c : Fin t) : Function.Injective (keepPort c) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals by_cases z : c.val%2=0 <;> simp [keepPort,z] at e

private theorem keep_surj {t : ℕ} (c : Fin t) (p : Fin 3) (hn : p≠omitted c) :
    ∃ j : Fin 2,keepPort c j=p := by
  fin_cases p
  · by_cases e : c.val%2=0
    · exact ⟨0,by simp [keepPort,e]⟩
    · exfalso; exact hn (by simp [omitted,e])
  · by_cases e : c.val%2=0
    · exfalso; exact hn (by simp [omitted,e])
    · exact ⟨0,by simp [keepPort,e]⟩
  · exact ⟨1,by simp [keepPort]⟩

private abbrev Choice (t : ℕ) := oddHub t ⊕ ((Fin t × Fin 2) ⊕ (Leaf t × capKeep))

private def chosen {t : ℕ} : Choice t→V t
  | .inl a => spine a.val
  | .inr (.inl (a,p)) => tri a (keepPort a p)
  | .inr (.inr (a,p)) => leaf a p.val

private theorem chosen_inj (t : ℕ) : Function.Injective (chosen (t:=t)) := by
  intro a b h
  rcases a with a|⟨a,p⟩|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩|⟨b,q⟩
  all_goals simp only [chosen,spine,tri,leaf,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
    Sum.inr_ne_inl,Prod.mk.injEq,Subtype.ext_iff] at h ⊢
  · exact h
  · obtain ⟨e,q⟩ := h
    subst b
    exact ⟨rfl,keep_inj a q⟩
  · exact h

private def chooseCover (t : ℕ) : Finset (V t) := univ.map ⟨chosen,chosen_inj t⟩

private theorem memHub {t : ℕ} (c : Fin (t+1)) (h : c.val%2=1) :
    spine c∈chooseCover t :=
  mem_map.mpr ⟨.inl ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩⟩,mem_univ _,rfl⟩

private theorem memTri {t : ℕ} (c : Fin t) (p : Fin 3) (h : p≠omitted c) :
    tri c p∈chooseCover t := by
  obtain ⟨j,rfl⟩ := keep_surj c p h
  exact mem_map.mpr ⟨.inr (.inl (c,j)),mem_univ _,rfl⟩

private theorem memCap {t : ℕ} (c : Leaf t) {p : Fin 9} (h : p∈capKeep) :
    leaf c p∈chooseCover t :=
  mem_map.mpr ⟨.inr (.inr (c,⟨p,h⟩)),mem_univ _,rfl⟩

private theorem cap_witness : ∀ p q,localAdj p q→p∈capKeep ∨ q∈capKeep :=
  by decide +kernel

private theorem attach_covered {t : ℕ} (c : Fin t) (p : Fin 3) :
    (Sum.inl (triHub c p) : V t)∈chooseCover t ∨ tri c p∈chooseCover t := by
  by_cases h : p=omitted c
  · subst p
    left
    by_cases e : c.val%2=0
    · have q : (Sum.inl (triHub c (omitted c)) : V t)=spine c.succ := by
        simp [triHub,omitted,e,spine]
      rw [q]
      apply memHub
      change (c.val+1)%2=1
      omega
    · have q : (Sum.inl (triHub c (omitted c)) : V t)=spine c.castSucc := by
        simp [triHub,omitted,e,spine]
      rw [q]
      apply memHub
      change c.val%2=1
      omega
  · exact .inr (memTri c p h)

theorem cover_witness (t : ℕ) : Covers (G t) (chooseCover t) := by
  intro a b e
  rcases a with h|⟨a,p⟩|⟨a,p⟩ <;> rcases b with h'|⟨b,q⟩|⟨b,q⟩
  · exact e.elim
  · have q' : h=triHub b q := e
    rw [q']
    exact attach_covered b q
  · have q' : q=2 := e.2
    subst q
    exact .inr (memCap b (by decide +kernel))
  · have q' : h'=triHub a p := e
    rw [q']
    exact (attach_covered a p).symm
  · obtain ⟨e,ne⟩ := e
    subst b
    by_cases h : p=omitted a
    · exact .inr (memTri a q (fun f=>ne (h.trans f.symm)))
    · exact .inl (memTri a p h)
  · exact e.elim
  · have p' : p=2 := e.2
    subst p
    exact .inl (memCap a (by decide +kernel))
  · exact e.elim
  · rcases cap_witness _ _ e.2 with qp|qq
    · exact .inl (memCap a qp)
    · exact .inr (memCap b qq)

private theorem cover_card (t : ℕ) : (chooseCover t).card=20*t+18+(t+1)/2 := by
  have h : (oddHub t).card=(t+1)/2 := by
    simpa [oddHub] using (ClawFreeTree.color_count (t+1) 1 (by decide))
  have q : capKeep.card=6 := by decide +kernel
  unfold chooseCover
  rw [card_map,card_univ]
  change Fintype.card (Choice t)=_
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_bool,h,q,leaves_card]
  omega

theorem cover_exact (t : ℕ) : coverNumber (G t)=20*t+18+(t+1)/2 :=
  le_antisymm (Nat.sInf_le ⟨chooseCover t,cover_witness t,cover_card t⟩) (cover_lower t)

theorem scaled_gap_exact (t : ℕ) :
    3*coverNumber (G t)=4*matchingNumber (G t)+3*((t+1)/2)+2 := by
  rw [cover_exact,matching_exact]
  omega

theorem no_affine_slope_below_family_limit (a b extra : ℕ) (sl : 30*a<41*b) :
    ∃ t,0<t ∧ a*matchingNumber (G t)+extra<b*coverNumber (G t) := by
  let k := extra+13*a+1
  refine ⟨2*k,by dsimp [k]; omega,?_⟩
  rw [matching_exact,cover_exact]
  have d : (2*k+1)/2=k := by omega
  rw [d]
  have p := Nat.mul_le_mul_right k (show 30*a+1≤41*b by omega)
  have ke : k=extra+13*a+1 := rfl
  nlinarith

#print axioms cover_exact
#print axioms no_affine_slope_below_family_limit
#print axioms scaled_gap_exact
end
end CubicHubTreeModel
