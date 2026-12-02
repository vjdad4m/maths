import PlanarSaturation
import Mathlib.Tactic.FinCases

namespace ChainGraph
open Finset SimpleGraph PlanarSaturation

abbrev Vert (t : ℕ) := Fin t × V

def port : V → Prop := fun v => v=9 ∨ v=14 ∨ v=5 ∨ v=8

instance (v : V) : Decidable (port v) :=
  inferInstanceAs (Decidable ((_ ∨ _ ∨ _ ∨ _)))

def corePair (u v : V) : Prop := ∃ i : E, i ≠ 13 ∧ i ≠ 18 ∧ ends i={u,v}
instance (u v : V) : Decidable (corePair u v) :=
  inferInstanceAs (Decidable (∃ i : E, i ≠ 13 ∧ i ≠ 18 ∧ ends i={u,v}))

def localCore (v : V) : Finset V := univ.filter (corePair v)

def patch {t : ℕ} (x : Vert t) : Option (Vert t) :=
  if x.2=9 then
    some (if h : 0 < x.1.val then (⟨x.1.val-1,by have := x.1.isLt; omega⟩,5) else (x.1,14))
  else if x.2=14 then
    some (if h : 0 < x.1.val then (⟨x.1.val-1,by have := x.1.isLt; omega⟩,8) else (x.1,9))
  else if x.2=5 then
    some (if h : x.1.val+1 < t then (⟨x.1.val+1,h⟩,9) else (x.1,8))
  else if x.2=8 then
    some (if h : x.1.val+1 < t then (⟨x.1.val+1,h⟩,14) else (x.1,5))
  else none

theorem patch_reverse {t : ℕ} (x y : Vert t) (h : patch x=some y) :
    patch y=some x := by
  rcases x with ⟨i,u⟩
  by_cases a : u=9
  · subst u
    by_cases h₀ : 0 < i.val
    · simp [patch,h₀] at h
      rw [← h]
      have h₁ : i.val-1+1 < t := by have := i.isLt; omega
      simp [patch,h₁]
      exact Fin.ext (by change i.val-1+1=i.val; omega)
    · simp [patch,h₀] at h
      rw [← h]
      simp [patch,h₀]
  by_cases b : u=14
  · subst u
    by_cases h₀ : 0 < i.val
    · simp [patch,h₀] at h
      rw [← h]
      have h₁ : i.val-1+1 < t := by have := i.isLt; omega
      simp [patch,h₁]
      exact Fin.ext (by change i.val-1+1=i.val; omega)
    · simp [patch,h₀] at h
      rw [← h]
      simp [patch,h₀]
  by_cases c : u=5
  · subst u
    by_cases h₀ : i.val+1 < t
    · simp [patch,h₀] at h
      rw [← h]
      simp [patch]
    · simp [patch,h₀] at h
      rw [← h]
      simp [patch,h₀]
  by_cases d : u=8
  · subst u
    by_cases h₀ : i.val+1 < t
    · simp [patch,h₀] at h
      rw [← h]
      simp [patch]
    · simp [patch,h₀] at h
      rw [← h]
      simp [patch,h₀]
  simp [patch,a,b,c,d] at h

theorem patch_port {t : ℕ} (x y : Vert t) (h : patch x=some y) : port x.2 := by
  unfold port
  by_contra hn
  push Not at hn
  simp [patch,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2] at h

theorem patch_different {t : ℕ} (x y : Vert t) (h : patch x=some y) :
    x.2≠y.2 := by
  have hp := patch_port x y h
  rcases x with ⟨i,v⟩
  change v=9 ∨ v=14 ∨ v=5 ∨ v=8 at hp
  rcases hp with rfl|rfl|rfl|rfl <;>
    simp [patch] at h <;> split at h <;> rw [← h] <;> simp

private theorem core_symmetric {u v : V} (h : corePair u v) : corePair v u := by
  obtain ⟨e,he,hf,hg⟩ := h
  exact ⟨e,he,hf,hg.trans (pair_comm _ _)⟩

private theorem core_loopless (u : V) : ¬corePair u u := by
  rintro ⟨e,_,_,h⟩
  have hc : (ends e).card=2 := by simp [ends,distinct_ends]
  rw [h] at hc
  simp at hc

def chain (t : ℕ) : SimpleGraph (Vert t) where
  Adj x y := (x.1=y.1 ∧ corePair x.2 y.2) ∨ patch x=some y
  symm := ⟨by
    intro x y h
    rcases h with ⟨h,hh⟩|h
    · exact Or.inl ⟨h.symm,core_symmetric hh⟩
    · exact Or.inr (patch_reverse x y h)⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨_,h⟩|h
    · exact core_loopless _ h
    · exact patch_different _ _ h rfl⟩

noncomputable instance (t : ℕ) : DecidableRel (chain t).Adj := Classical.decRel _

def degreeWithin (v : V) : ℕ := (localCore v).card

private theorem local_deg : ∀ v : V, degreeWithin v+(if port v then 1 else 0)=3 := by decide

private theorem port_exists {t : ℕ} (x : Vert t) : (patch x).isSome ↔ port x.2 := by
  unfold port
  by_cases a : x.2=9 <;> by_cases b : x.2=14 <;>
    by_cases c : x.2=5 <;> by_cases d : x.2=8 <;> simp [patch,a,b,c,d]

private theorem no_port_edge_in_core : ¬corePair 9 14 ∧ ¬corePair 14 9 ∧
    ¬corePair 5 8 ∧ ¬corePair 8 5 := by decide

theorem patch_separate {t : ℕ} (x y : Vert t) (h : patch x=some y) :
    ¬(x.1=y.1 ∧ corePair x.2 y.2) := by
  have hp := patch_port x y h
  rcases x with ⟨i,v⟩
  change v=9 ∨ v=14 ∨ v=5 ∨ v=8 at hp
  rcases hp with rfl|rfl|rfl|rfl
  · by_cases hi : 0 < i.val
    · simp [patch,hi] at h
      rw [← h]
      rintro ⟨hh,_⟩
      have impossible := congrArg Fin.val hh
      change i.val=i.val-1 at impossible
      omega
    · simp [patch,hi] at h
      rw [← h]
      exact fun q => no_port_edge_in_core.1 q.2
  · by_cases hi : 0 < i.val
    · simp [patch,hi] at h
      rw [← h]
      rintro ⟨hh,_⟩
      have impossible := congrArg Fin.val hh
      change i.val=i.val-1 at impossible
      omega
    · simp [patch,hi] at h
      rw [← h]
      exact fun q => no_port_edge_in_core.2.1 q.2
  · by_cases hi : i.val+1 < t
    · simp [patch,hi] at h
      rw [← h]
      rintro ⟨hh,_⟩
      have impossible := congrArg Fin.val hh
      change i.val=i.val+1 at impossible
      omega
    · simp [patch,hi] at h
      rw [← h]
      exact fun q => no_port_edge_in_core.2.2.1 q.2
  · by_cases hi : i.val+1 < t
    · simp [patch,hi] at h
      rw [← h]
      rintro ⟨hh,_⟩
      have impossible := congrArg Fin.val hh
      change i.val=i.val+1 at impossible
      omega
    · simp [patch,hi] at h
      rw [← h]
      exact fun q => no_port_edge_in_core.2.2.2 q.2

theorem cubic (t : ℕ) (x : Vert t) : (chain t).degree x=3 := by
  classical
  let I := (localCore x.2).image (Prod.mk x.1)
  have hc : I.card=degreeWithin x.2 := by
    exact card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
  have hm (y : Vert t) : y∈I ↔ x.1=y.1 ∧ corePair x.2 y.2 := by
    rcases y with ⟨j,w⟩
    simp [I,localCore,eq_comm,and_comm]
  cases he : patch x with
  | none =>
    have H : (chain t).neighborFinset x=I := by
      ext y
      rw [mem_neighborFinset,hm]
      change (_ ∨ patch x=some y) ↔ _
      simp [he]
    change ((chain t).neighborFinset x).card=3
    rw [H,hc]
    have hn : ¬ port x.2 := fun hh => by
      have q := (port_exists x).mpr hh
      simp [he] at q
    simpa [hn] using local_deg x.2
  | some y =>
    have H : (chain t).neighborFinset x=insert y I := by
      ext z
      rw [mem_neighborFinset,mem_insert,hm]
      change (_ ∨ patch x=some z) ↔ _
      simp [he,eq_comm,or_comm]
    have hn : y∉I := fun hy => patch_separate x y he ((hm y).mp hy)
    change ((chain t).neighborFinset x).card=3
    rw [H,card_insert_of_notMem hn,hc]
    simpa [patch_port x y he] using local_deg x.2

#print axioms cubic

private def originParent : V → V := ![0,5,11,0,0,0,3,1,13,4,6,3,17,4,15,16,13,8]
private def originDepth : V → ℕ := ![0,2,3,1,1,1,2,3,3,2,3,2,5,2,5,4,3,4]
private theorem root_step : ∀ v : V, v ≠ 0 →
    corePair (originParent v) v ∧ originDepth (originParent v) < originDepth v := by decide

private theorem to_local_origin {t : ℕ} (i : Fin t) (v : V) :
    (chain t).Reachable (i,0) (i,v) := by
  induction hn : originDepth v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v=0
    · subst v; exact .rfl
    · have ⟨e,lt⟩ := root_step v hv
      have h := ih (originDepth (originParent v)) (hn ▸ lt) (originParent v) rfl
      have he : (chain t).Adj (i,originParent v) (i,v) := Or.inl ⟨rfl,e⟩
      exact h.trans he.reachable

theorem join_first {t : ℕ} (i : Fin t) (h : i.val+1 < t) :
    patch (i,(5:V))=some (⟨i.val+1,h⟩,9) := by simp [patch,h]

theorem join_second {t : ℕ} (i : Fin t) (h : i.val+1 < t) :
    patch (i,(8:V))=some (⟨i.val+1,h⟩,14) := by simp [patch,h]

theorem connected (t : ℕ) (ht : 0 < t) : (chain t).Connected := by
  let i₀ : Fin t := ⟨0,ht⟩
  let : Nonempty (Vert t) := ⟨(i₀,0)⟩
  have H (i : Fin t) : (chain t).Reachable (i₀,0) (i,0) := by
    induction hn : i.val using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases hz : i.val=0
      · have he : i=i₀ := Fin.ext hz
        rw [he]
      · let j : Fin t := ⟨i.val-1,by have := i.isLt; omega⟩
        have hji : j.val+1=i.val := by change i.val-1+1=i.val; omega
        have hjlt : j.val+1 < t := hji ▸ i.isLt
        have ei : (⟨j.val+1,hjlt⟩ : Fin t)=i := Fin.ext hji
        have step := join_first j hjlt
        rw [ei] at step
        have hstep : (chain t).Adj (j,5) (i,9) := Or.inr step
        have hh : j.val < n := by rw [← hn]; omega
        exact (ih j.val hh j rfl).trans
          ((to_local_origin j 5).trans (hstep.reachable.trans (to_local_origin i 9).symm))
  have from0 (z : Vert t) : (chain t).Reachable (i₀,0) z :=
    (H z.1).trans (to_local_origin z.1 z.2)
  exact SimpleGraph.Connected.mk fun u v => (from0 u).symm.trans (from0 v)

def totalD (t : ℕ) : Finset (Vert t) := univ ×ˢ D0
def TotalDom (t : ℕ) (D : Finset (Vert t)) : Prop :=
  ∀ v, ∃ d∈D, (chain t).Adj v d

private theorem core_dom : ∀ v : V, ∃ d∈D0,corePair v d := by decide

theorem totalD_valid (t : ℕ) : TotalDom t (totalD t) := by
  intro x
  obtain ⟨y,hy,he⟩ := core_dom x.2
  exact ⟨(x.1,y),mem_product.mpr ⟨mem_univ _,hy⟩,Or.inl ⟨rfl,he⟩⟩

theorem totalD_size (t : ℕ) : (totalD t).card=6*t := by
  simp [totalD,PlanarSaturation.dom_upper.2,Nat.mul_comm]

theorem total_lower (t : ℕ) (D : Finset (Vert t)) (hD : TotalDom t D) :
    6*t≤D.card := by
  classical
  have H : (univ : Finset (Vert t)) ⊆ D.biUnion (fun x => (chain t).neighborFinset x) := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hD x
    exact mem_biUnion.mpr ⟨y,hy,((chain t).mem_neighborFinset _ _).mpr hxy.symm⟩
  have h₁ := card_le_card H
  have h₂ : (D.biUnion (fun x => (chain t).neighborFinset x)).card ≤ 3*D.card := by
    calc _ ≤ ∑ y∈D, ((chain t).neighborFinset y).card := card_biUnion_le
      _ = ∑ _y∈D, 3 := sum_congr rfl fun y _ => cubic t y
      _ = _ := by simp [Nat.mul_comm]
  have h₀ : (univ : Finset (Vert t)).card=18*t := by simp [Vert,Nat.mul_comm]
  omega

noncomputable def totalNumber (t : ℕ) :=
  sInf {n : ℕ | ∃ D : Finset (Vert t),TotalDom t D ∧ D.card=n}

theorem exact_total (t : ℕ) : totalNumber t=6*t := by
  have hD : 6*t∈{n : ℕ | ∃ D : Finset (Vert t),TotalDom t D ∧ D.card=n} :=
    ⟨totalD t,totalD_valid t,totalD_size t⟩
  apply le_antisymm (Nat.sInf_le hD)
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem ⟨_,hD⟩
  exact (total_lower t _ hd).trans he.le

#print axioms connected
#print axioms exact_total
end ChainGraph
