import PlanarSaturation
import Mathlib.Tactic.FinCases

/-! Local certificate for chaining cubic planar counterexample blocks.
The two removed edges are 9--14 (left) and 5--8 (right).
The four bits denote vertices matched across the exterior of the block. -/
namespace PlanarSaturationChain
open Finset SimpleGraph PlanarSaturation

def core : List E := indices.filter fun e => e != 13 && e != 18

def portMask (m : Fin 16) (v : V) : Bool :=
  ((v==9 && m.val.testBit 0) || (v==14 && m.val.testBit 1)) ||
  ((v==5 && m.val.testBit 2) || (v==8 && m.val.testBit 3))

def externalCount (m : Fin 16) : ℕ := (occupied (portMask m)).card

private theorem local_free (U : V → Bool) (i : E) :
    free U i=true ↔ Disjoint (occupied U) (ends i) := by
  simp [free, occupied, ends, Finset.disjoint_left]
  grind

private theorem local_touching (i j : E) :
    touching i j=true ↔ ¬Disjoint (ends i) (ends j) := by
  have H (a b c d : V) :
      ((a==c || a==d) || (b==c || b==d))=true ↔
      ¬Disjoint ({a,b}:Finset V) {c,d} := by
    simp [Finset.disjoint_left]
    tauto
  exact H _ _ _ _

private theorem local_add (U : V → Bool) (i : E) :
    occupied (add U i)=occupied U ∪ ends i := by
  ext v
  simp [occupied,add,ends]
  tauto

def miss (U : V → Bool) : Option E := core.find? (free U)

def trialCore : ℕ → (V → Bool) → Bool
  | 0, U => (miss U).isNone
  | k+1, U => match miss U with
    | none => true
    | some e => core.any fun a => free U a && touching a e && trialCore k (add U a)

private theorem local_trial_complete (k : ℕ) (U : V → Bool) (M : Finset E)
    (hs : M.card≤k) (hm : Matching M)
    (hcore : ∀ a∈M, a∈core)
    (hfree : ∀ a∈M, Disjoint (occupied U) (ends a))
    (hcover : ∀ e∈core, ¬Disjoint (occupied U) (ends e) ∨ ∃ a∈M, ¬Disjoint (ends a) (ends e)) :
    trialCore k U = true := by
  induction k generalizing U M with
  | zero =>
    have hM : M=∅ := card_eq_zero.mp (by omega)
    rw [hM] at hcover
    cases hf : miss U with
    | none => simp [trialCore,hf]
    | some e =>
      have hm : e∈core := List.mem_of_find?_eq_some hf
      have hf' : Disjoint (occupied U) (ends e) := (local_free U e).mp (List.find?_some hf)
      exact ((hcover e hm).elim (fun h => h hf') (by simp)).elim
  | succ k ih =>
    cases hf : miss U with
    | none => simp [trialCore,hf]
    | some e =>
      have hcoe : e∈core := List.mem_of_find?_eq_some hf
      have hf' : Disjoint (occupied U) (ends e) := (local_free U e).mp (List.find?_some hf)
      obtain ⟨a,ma,ha⟩ := (hcover e hcoe).resolve_left (by simp [hf'])
      have hc : (M.erase a).card≤k := by
        have h := card_erase_add_one ma
        omega
      have sub : M.erase a ⊆ M := fun _ h => (mem_erase.mp h).2
      have hm' : Matching (M.erase a) := fun b hb c hc => hm b (sub hb) c (sub hc)
      have hfree' : ∀ b∈M.erase a, Disjoint (occupied (add U a)) (ends b) := by
        intro b hb
        obtain ⟨ne,mb⟩ := mem_erase.mp hb
        rw [local_add]
        exact disjoint_union_left.mpr ⟨hfree b mb, hm a ma b mb ne.symm⟩
      have hcover' (e : E) (he : e∈core) :
          ¬Disjoint (occupied (add U a)) (ends e) ∨ ∃ b∈M.erase a, ¬Disjoint (ends b) (ends e) := by
        rw [local_add]
        rcases hcover e he with hh|⟨b,hb,hh⟩
        · exact Or.inl fun he => hh (disjoint_union_left.mp he).1
        · by_cases eq : b=a
          · exact Or.inl fun he => hh (eq ▸ (disjoint_union_left.mp he).2)
          · exact Or.inr ⟨b,mem_erase.mpr ⟨eq,hb⟩,hh⟩
      rw [trialCore,hf,List.any_eq_true]
      refine ⟨a,hcore a ma,?_⟩
      simp [(local_free U a).mpr (hfree a ma),(local_touching a e).mpr ha,
        ih (add U a) (M.erase a) hc hm' (fun b hb => hcore b (sub hb)) hfree' hcover']

def lowAllowed (m : Fin 16) : Bool := m==3 || m==9

def budget (m : Fin 16) : ℕ :=
  ( (if lowAllowed m then 11 else 12) - externalCount m)/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_0 : trialCore (budget 0) (portMask 0) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_1 : trialCore (budget 1) (portMask 1) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_2 : trialCore (budget 2) (portMask 2) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_3 : trialCore (budget 3) (portMask 3) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_4 : trialCore (budget 4) (portMask 4) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_5 : trialCore (budget 5) (portMask 5) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_6 : trialCore (budget 6) (portMask 6) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_7 : trialCore (budget 7) (portMask 7) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_8 : trialCore (budget 8) (portMask 8) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_9 : trialCore (budget 9) (portMask 9) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_10 : trialCore (budget 10) (portMask 10) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_11 : trialCore (budget 11) (portMask 11) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_12 : trialCore (budget 12) (portMask 12) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_13 : trialCore (budget 13) (portMask 13) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_14 : trialCore (budget 14) (portMask 14) = false := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem blocked_15 : trialCore (budget 15) (portMask 15) = false := by decide
private theorem blocked : ∀ m : Fin 16, trialCore (budget m) (portMask m) = false := by
  intro m
  fin_cases m
  · exact blocked_0
  · exact blocked_1
  · exact blocked_2
  · exact blocked_3
  · exact blocked_4
  · exact blocked_5
  · exact blocked_6
  · exact blocked_7
  · exact blocked_8
  · exact blocked_9
  · exact blocked_10
  · exact blocked_11
  · exact blocked_12
  · exact blocked_13
  · exact blocked_14
  · exact blocked_15

private theorem maxExt : ∀ m : Fin 16, externalCount m≤4 := by decide

private theorem cheapBits : ∀ m : Fin 16, lowAllowed m=true →
    portMask m 9=true ∧ portMask m 5=false := by decide

/-- Each matching fragment covers at least 12 vertices, counting ports that
were matched outside this block. A 12-vertex fragment necessarily matches
outward at left vertex 9 and does not match outward at right vertex 5. -/
theorem local_matched_bound (m : Fin 16) (M : Finset E) (hm : Matching M)
    (hcore : ∀ a∈M, a∈core)
    (hfree : ∀ a∈M, Disjoint (occupied (portMask m)) (ends a))
    (hcover : ∀ e∈core, ¬Disjoint (occupied (portMask m)) (ends e) ∨
      ∃ a∈M, ¬Disjoint (ends a) (ends e)) :
    12≤2*M.card+externalCount m ∧
    (2*M.card+externalCount m=12 → portMask m 9=true ∧ portMask m 5=false) := by
  have h : ¬ M.card≤budget m := by
    intro he
    have hc := local_trial_complete (budget m) (portMask m) M he hm hcore hfree hcover
    rw [blocked] at hc
    contradiction
  have lm := maxExt m
  by_cases e : lowAllowed m=true
  · have hg : budget m = (11 - externalCount m)/2 := by simp [budget,e]
    rw [hg] at h
    exact ⟨by omega, fun _ => cheapBits m e⟩
  · have hg : budget m = (12 - externalCount m)/2 := by simp [budget,e]
    rw [hg] at h
    exact ⟨by omega, fun q => (by omega : False).elim⟩

theorem consecutive_occupations (m n : Fin 16) (M N : Finset E)
    (hM : Matching M) (hN : Matching N)
    (cm : ∀ a∈M, a∈core) (cn : ∀ a∈N, a∈core)
    (fm : ∀ a∈M, Disjoint (occupied (portMask m)) (ends a))
    (fn : ∀ a∈N, Disjoint (occupied (portMask n)) (ends a))
    (hm : ∀ e∈core, ¬Disjoint (occupied (portMask m)) (ends e) ∨
      ∃ a∈M, ¬Disjoint (ends a) (ends e))
    (hn : ∀ e∈core, ¬Disjoint (occupied (portMask n)) (ends e) ∨
      ∃ a∈N, ¬Disjoint (ends a) (ends e))
    (hbridge : portMask m 5=portMask n 9) :
    25≤(2*M.card+externalCount m)+(2*N.card+externalCount n) := by
  have e := local_matched_bound m M hM cm fm hm
  have f := local_matched_bound n N hN cn fn hn
  by_contra nq
  have me := (e.2 (by omega)).2
  have ne := (f.2 (by omega)).1
  rw [me,ne] at hbridge
  contradiction

#print axioms local_matched_bound
#print axioms consecutive_occupations
end PlanarSaturationChain
