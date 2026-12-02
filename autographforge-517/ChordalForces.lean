import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

namespace ChordalForces
open Finset SimpleGraph
abbrev V := Fin 10
def mask (v : V) : ℕ := ![574,933,411,85,77,3,24,6,6,3] v
def A (v w : V) : Prop := (mask v).testBit w.val = true
instance (v w : V) : Decidable (A v w) := inferInstanceAs (Decidable ((mask v).testBit w.val = true))
private theorem a_symm : ∀ v w, A v w → A w v := by decide
private theorem a_loop : ∀ v, ¬A v v := by decide
def G : SimpleGraph V where
  Adj := A
  symm := ⟨a_symm⟩
  loopless := ⟨a_loop⟩
instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel A)

def rank (v : V) : ℕ := ![7,8,6,2,3,0,1,4,5,9] v
theorem rank_inj : Function.Injective rank := by decide +revert
theorem elim_order : ∀ u v w : V, rank u<rank v → rank u<rank w →
  v≠w → G.Adj u v → G.Adj u w → G.Adj v w := by decide

private def parent (v : V) : V := ![0,0,0,0,0,0,3,1,1,0] v
private def level (v : V) : ℕ := ![0,1,1,1,1,1,2,2,2,1] v
private theorem parent_spec : ∀ v : V, v≠0 → G.Adj (parent v) v ∧ level (parent v)<level v := by decide

theorem connected : G.Connected := by
  have H (v : V) : G.Reachable 0 v := by
    induction hn : level v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v=0
      · subst v; exact .rfl
      · have ⟨e,lt⟩ := parent_spec v hv
        exact (ih (level (parent v)) (hn ▸ lt) (parent v) rfl).trans e.reachable
  exact SimpleGraph.Connected.mk fun u v => (H u).symm.trans (H v)

theorem even_degree : ∀ v, Even (G.degree v) := by
  have E : ∀ v : V, G.degree v % 2 = 0 := by decide
  exact fun v => Nat.even_iff.mpr (E v)

def Can (W : Finset V) (s u : V) : Prop :=
  s ∉ W ∧ u ∈ W ∧ G.Adj s u ∧ ∀ v ∈ W, G.Adj s v → v = u

private instance (W : Finset V) (s u : V) : Decidable (Can W s u) := by
  unfold Can
  infer_instance

inductive Trace : Finset V → Prop
  | done : Trace ∅
  | step {W : Finset V} {s u : V} : Can W s u → Trace (W.erase u) → Trace W

def Forcing (S : Finset V) : Prop := Trace (univ \ S)
def Total (S : Finset V) : Prop := ∀ v∈S, ∃ w∈S, G.Adj v w
instance (S : Finset V) : Decidable (Total S) := by unfold Total; infer_instance

def Restr (S : Finset V) : SimpleGraph V where
  Adj u v := u∈S ∧ v∈S ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => (G.loopless.irrefl _) h.2.2⟩
def InConnected (S : Finset V) : Prop := ∀ u∈S, ∀ v∈S, (Restr S).Reachable u v

def Fort (B : Finset V) : Prop :=
  B.Nonempty ∧ ∀ u∉B, ∀ v∈B, G.Adj u v → ∃ w∈B, G.Adj u w ∧ w≠v
instance (B : Finset V) : Decidable (Fort B) := by unfold Fort; infer_instance

private theorem trace_avoids_fort {B W : Finset V} (hB : Fort B) (h : Trace W) :
    ¬ B ⊆ W := by
  induction h with
  | done =>
    intro H
    obtain ⟨b,hb⟩ := hB.1
    exact notMem_empty b (H hb)
  | @step W s u e _ ih =>
    intro H
    apply ih
    intro b hb
    refine mem_erase.mpr ⟨?_,H hb⟩
    intro hbu
    subst b
    obtain ⟨w,hw,E,D⟩ := hB.2 s (fun h => e.1 (H h)) u hb e.2.2.1
    exact D (e.2.2.2 w (H hw) E)

theorem hits_fort {B S : Finset V} (hB : Fort B) (h : Forcing S) : ¬ Disjoint S B := by
  intro hd
  apply trace_avoids_fort hB h
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun hs => (Finset.disjoint_left.mp hd hs hv).elim⟩

def P₁ : Finset V := {5,9}
def P₂ : Finset V := {7,8}
def P₃ : Finset V := {3,4}
def C : Finset V := {3,4,6}
theorem smallForts : Fort P₁ ∧ Fort P₂ ∧ Fort P₃ := by decide

def Cross (S : Finset V) : Prop :=
  ∃ a∈S, a∈C ∧ ∃ b∈S, b∉C ∧ G.Adj a b
instance (S : Finset V) : Decidable (Cross S) := by unfold Cross; infer_instance

private theorem walkCross {S : Finset V} {u v : V} (p : (Restr S).Walk u v)
    (hu : u∈C) (hv : v∉C) : Cross S := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons a b c e _ ih =>
    by_cases h : b∈C
    · exact ih h hv
    · exact ⟨a,e.1,hu,b,e.2.1,h,e.2.2⟩

private theorem stepNeighbor {S : Finset V} {u v : V} (h : (Restr S).Reachable u v)
    (hne : u≠v) : ∃ w∈S, G.Adj u w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons e _ => exact ⟨_,e.2.1,e.2.2⟩

private theorem total_cross {S : Finset V} (h : Forcing S) (hc : InConnected S) :
    Total S ∧ Cross S := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (hits_fort smallForts.1 h)
  obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp (hits_fort smallForts.2.2 h)
  have cut : ∀ v : V, (v∈P₁ → v∉C) ∧ (v∈P₃ → v∈C) := by decide
  have xout := (cut x).1 hx'
  have yin := (cut y).2 hy'
  refine ⟨?_,?_⟩
  · intro v hv
    by_cases vc : v∈C
    · exact stepNeighbor (hc v hv x hx) (fun e => xout (e ▸ vc))
    · exact stepNeighbor (hc v hv y hy) (fun e => vc (e ▸ yin))
  · obtain ⟨p⟩ := hc y hy x hx
    exact walkCross p yin xout

def bigForts : Finset (Finset V) :=
  {P₁,P₂,P₃,
   {3,6,5,7},{3,6,5,8},{3,6,9,7},{3,6,9,8},
   {4,6,5,7},{4,6,5,8},{4,6,9,7},{4,6,9,8}}
set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem allForts : ∀ B∈bigForts, Fort B := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 9000 in
theorem small_connected_certificate :
  ∀ S : Finset V, S.card≤5 → Total S → Cross S →
    ∃ B∈bigForts, Disjoint S B := by decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem small_total_certificate :
  ∀ S : Finset V, S.card≤4 → Total S →
    Disjoint S P₁ ∨ Disjoint S P₂ ∨ Disjoint S P₃ := by decide

theorem connected_min {S : Finset V} (h : Forcing S) (hc : InConnected S) : 6≤S.card := by
  by_contra hb
  obtain ⟨ht,hcut⟩ := total_cross h hc
  obtain ⟨B,hB,hd⟩ := small_connected_certificate S (by omega) ht hcut
  exact hits_fort (allForts B hB) h hd

theorem total_min {S : Finset V} (h : Forcing S) (ht : Total S) : 5≤S.card := by
  by_contra hb
  rcases small_total_certificate S (by omega) ht with hd|hd|hd
  · exact hits_fort smallForts.1 h hd
  · exact hits_fort smallForts.2.1 h hd
  · exact hits_fort smallForts.2.2 h hd

def totalWitness : Finset V := {1,3,4,5,7}
def connectedWitness : Finset V := {0,1,3,4,5,7}
theorem total_upper : totalWitness.card=5 ∧ Total totalWitness ∧ Forcing totalWitness := by
  refine ⟨by decide,by decide,?_⟩
  unfold Forcing totalWitness
  refine Trace.step (s:=5) (u:=0) (by decide)
    (Trace.step (s:=7) (u:=2) (by decide)
    (Trace.step (s:=0) (u:=9) (by decide)
    (Trace.step (s:=1) (u:=8) (by decide)
    (Trace.step (s:=3) (u:=6) (by decide) ?_))))
  have e : (((((univ \ ({1,3,4,5,7}:Finset V)).erase 0).erase 2).erase 9).erase 8).erase 6 = ∅ := by decide
  rw [e]
  exact Trace.done

theorem connected_upper : connectedWitness.card=6 ∧ InConnected connectedWitness ∧
    Forcing connectedWitness := by
  refine ⟨by decide,?_,?_⟩
  · have hs : ∀ v ∈ connectedWitness, v=0 ∨ G.Adj 0 v ∨ G.Adj 1 v := by decide
    have H (v : V) (hv : v ∈ connectedWitness) : (Restr connectedWitness).Reachable 0 v := by
      rcases hs v hv with rfl|e|e
      · exact .rfl
      · exact (show (Restr connectedWitness).Adj 0 v from ⟨by decide,hv,e⟩).reachable
      · have E : (Restr connectedWitness).Adj 0 1 := ⟨by decide,by decide,by decide⟩
        exact E.reachable.trans (show (Restr connectedWitness).Adj 1 v from ⟨by decide,hv,e⟩).reachable
    exact fun u hu v hv => (H u hu).symm.trans (H v hv)
  · unfold Forcing connectedWitness
    refine Trace.step (s:=7) (u:=2) (by decide)
      (Trace.step (s:=0) (u:=9) (by decide)
      (Trace.step (s:=1) (u:=8) (by decide)
      (Trace.step (s:=3) (u:=6) (by decide) ?_)))
    have e : ((((univ \ ({0,1,3,4,5,7}:Finset V)).erase 2).erase 9).erase 8).erase 6 = ∅ := by decide
    rw [e]
    exact Trace.done

private theorem cycle_neighbors {n : ℕ} (i : Fin (n+4)) :
    let a := i-1
    let b := i+1
    (cycleGraph (n+4)).Adj i a ∧ (cycleGraph (n+4)).Adj i b ∧
    a ≠ b ∧ ¬(cycleGraph (n+4)).Adj a b := by
  dsimp only
  have two : ((1 : Fin (n+4))+1).val=2 := by
    change (1+1)%(n+4)=2
    exact Nat.mod_eq_of_lt (by omega)
  have th : ((1 : Fin (n+4))+1+1).val=3 := by
    rw [Fin.val_add,two]
    change (2+1)%(n+4)=3
    exact Nat.mod_eq_of_lt (by omega)
  have e0 : ((1 : Fin (n+4))+1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [two] at this
    change 2=0 at this
    omega
  have e1 : ((1 : Fin (n+4))+1) ≠ 1 := by
    intro e
    have := congrArg Fin.val e
    rw [two] at this
    change 2=1 at this
    omega
  have e3 : ((1 : Fin (n+4))+1+1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [th] at this
    change 3=0 at this
    omega
  constructor
  · rw [cycleGraph_adj]
    exact Or.inl (sub_sub_cancel i 1)
  constructor
  · rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left i 1)
  constructor
  · intro e
    have h : i = (i+1)+1 := (sub_eq_iff_eq_add).mp e
    rw [add_assoc] at h
    exact e0 (add_left_cancel (h.symm.trans (add_zero i).symm))
  · intro he
    rw [cycleGraph_adj] at he
    rcases he with h|h
    · have h' : i-1=(i+1)+1 := (sub_eq_iff_eq_add').mp h
      have hh : i=((i+1)+1)+1 := (sub_eq_iff_eq_add).mp h'
      simp only [add_assoc] at hh
      exact e3 (add_left_cancel (hh.symm.trans (add_zero i).symm))
    · have h' : i+1=(i-1)+1 := (sub_eq_iff_eq_add').mp h
      rw [sub_add_cancel] at h'
      exact e1 (by
        have H : (1 : Fin (n+4))=0 := add_left_cancel (h'.trans (add_zero i).symm)
        simp [H])

/-- No induced cycle of length at least four. -/
theorem chordal (n : ℕ) : IsEmpty (cycleGraph (n+4) ↪g G) := by
  classical
  refine ⟨fun f => ?_⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n+4)))
    (fun j => rank (f j)) Finset.univ_nonempty
  have hb (j : Fin (n+4)) (ne : i≠j) : rank (f i) < rank (f j) := by
    have l := hmin j (mem_univ j)
    by_contra hn
    exact ne (f.injective (rank_inj (by omega)))
  obtain ⟨e₁,e₂,d,nh⟩ := cycle_neighbors i
  have E₁ : G.Adj (f i) (f (i-1)) := f.map_rel_iff.mpr e₁
  have E₂ : G.Adj (f i) (f (i+1)) := f.map_rel_iff.mpr e₂
  exact nh (f.map_rel_iff.mp
    (elim_order _ _ _ (hb _ e₁.ne) (hb _ e₂.ne) (fun h => d (f.injective h)) E₁ E₂))

theorem normalized_517 : G.Connected ∧ (∀ n, IsEmpty (cycleGraph (n+4) ↪g G)) ∧
    (∀ v, Even (G.degree v)) ∧
    (∃ S, S.card=5 ∧ Total S ∧ Forcing S) ∧
    (∀ S, Total S → Forcing S → 5≤S.card) ∧
    (∃ S, S.card=6 ∧ InConnected S ∧ Forcing S) ∧
    (∀ S, InConnected S → Forcing S → 6≤S.card) :=
  ⟨connected,chordal,even_degree,⟨totalWitness,total_upper⟩,fun _ ht hf => total_min hf ht,
    ⟨connectedWitness,connected_upper⟩,fun _ hc hf => connected_min hf hc⟩

#print axioms normalized_517
end ChordalForces
