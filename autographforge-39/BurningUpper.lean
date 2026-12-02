import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

namespace BurningUpper
open Finset SimpleGraph
open scoped ENat Classical

def BurnsIn {V : Type*} (H : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ src : Fin b→V, ∀ v, ∃ i : Fin b, H.edist v (src i) ≤ ((b-1-i.val : ℕ) : ℕ∞)

noncomputable def burning {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {b | BurnsIn H b}

def Dominates {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v∈S ∨ ∃ u∈S,H.Adj u v

noncomputable def domination {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {s | ∃ S : Finset V, S.card=s ∧ Dominates H S}

def HasRadius {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ u, ∀ v, H.edist v u≤(r:ℕ∞)

noncomputable def radius {V : Type*} (H : SimpleGraph V) : ℕ := sInf {r | HasRadius H r}

theorem burn_from_center {V : Type*} {H : SimpleGraph V} {r : ℕ} (h : HasRadius H r) :
    BurnsIn H (r+1) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun _ => u,fun v => ⟨0,?_⟩⟩
  have hr : r+1-1-(0:Fin (r+1)).val=r := by simp
  rw [hr]
  exact hu v

/-- Normalized AutoGraphForge row 34, on the full finite-radius domain. -/
theorem burning_le_radius_add_one {V : Type*} {H : SimpleGraph V}
    (h : ∃ r, HasRadius H r) : burning H≤radius H+1 := by
  have hr : HasRadius H (radius H) := Nat.sInf_mem (s:={r | HasRadius H r}) h
  exact Nat.sInf_le (s:={b | BurnsIn H b}) (burn_from_center hr)

theorem normalized_34 {V : Type*} [Fintype V] {H : SimpleGraph V} (hc : H.Connected) :
    burning H≤radius H+1 := by
  let _ : Nonempty V := hc.nonempty
  obtain ⟨u⟩ := hc.nonempty
  have hh : HasRadius H H.diam := by
    refine ⟨u,fun v => ?_⟩
    rw [← (hc.preconnected v u).coe_dist_eq_edist]
    exact_mod_cast H.dist_le_diam (H.connected_iff_ediam_ne_top.mp hc) (u:=v) (v:=u)
  exact burning_le_radius_add_one ⟨_,hh⟩

/-- Each dominating vertex is given a positive-radius ignition slot. A
reserve final ignition is sufficient even with multiple components. -/
theorem burn_from_dominating {V : Type*} [Nonempty V] {H : SimpleGraph V}
    {S : Finset V} (h : Dominates H S) : BurnsIn H (S.card+1) := by
  obtain ⟨base⟩ := ‹Nonempty V›
  let c := S.card
  let e : S ≃ Fin c := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let src (i : Fin (c+1)) : V := if hi : i.val<c then (e.symm ⟨i.val,hi⟩ : V) else base
  refine ⟨src,?_⟩
  intro v
  obtain ⟨u,hu,near⟩ : ∃ u∈S,H.edist v u≤1 := by
    rcases h v with hv|⟨u,hu,ha⟩
    · exact ⟨v,hv,by simp⟩
    · exact ⟨u,hu,(H.edist_eq_one_iff_adj.mpr ha.symm).le⟩
  let a : S := ⟨u,hu⟩
  let i := e a
  let j : Fin (c+1) := ⟨i.val,by have := i.isLt; omega⟩
  have hsrc : src j=u := by
    have hh : j.val<c := i.isLt
    simp [src,hh,j,i,a]
  have hlen : 1≤c+1-1-j.val := by
    have hi := i.isLt
    change i.val<c at hi
    dsimp [j]
    omega
  refine ⟨j,?_⟩
  rw [hsrc]
  exact near.trans (by exact_mod_cast hlen)

/-- Normalized AutoGraphForge row 39, valid even for disconnected graphs. -/
theorem normalized_39 {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    burning H≤domination H+1 := by
  let A : Set ℕ := {n | ∃ S : Finset V, S.card=n ∧ Dominates H S}
  have hw : (univ : Finset V).card∈A := ⟨univ,rfl,fun x => Or.inl (mem_univ x)⟩
  obtain ⟨S,hS,hD⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=domination H at hS
  have h := burn_from_dominating hD
  rw [hS] at h
  exact Nat.sInf_le (s:={b | BurnsIn H b}) h

#print axioms normalized_34
#print axioms normalized_39
end BurningUpper
