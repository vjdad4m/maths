import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice.Nat

/-! The harmonic degree potential increases under every valid largest-degree
Havel--Hakimi reduction. It bridges the final residue and the Slater budget. -/
namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

private def part (d : ℕ) : ℚ := 1/((d:ℚ)+1)

def score (D : Multiset ℕ) : ℚ := (D.map part).sum

private theorem score_add (D E : Multiset ℕ) : score (D+E)=score D+score E := by
  simp [score]

private theorem score_cons (d : ℕ) (D : Multiset ℕ) : score (d::ₘ D)=part d+score D := by
  simp [score]

/-- More general than a sorted Havel–Hakimi step: pick any d positive entries,
not necessarily the largest d, after removing an entry d at least as large as the touched entries. -/
def Reduction (D E : Multiset ℕ) : Prop :=
  ∃ (d : ℕ) (kept touched : Multiset ℕ),
    0<d ∧ D=d::ₘ (kept+touched) ∧ touched.card=d ∧
    (∀ t∈touched, 0<t ∧ t≤d) ∧ E=kept+touched.map (fun t => t-1)

inductive CompleteReduction : Multiset ℕ → ℕ → Prop
  | done (D : Multiset ℕ) (h : ∀ t∈D, t=0) : CompleteReduction D D.card
  | step {D E : Multiset ℕ} {r : ℕ} (h : Reduction D E) (rest : CompleteReduction E r) :
      CompleteReduction D r

private theorem individual_gain {d t : ℕ} (ht : 0<t) (htd : t≤d) :
    part t + 1/((d:ℚ)*((d:ℚ)+1)) ≤ part (t-1) := by
  have htq : 0 < (t:ℚ) := by exact_mod_cast ht
  have hdq : 0 < (d:ℚ) := by exact_mod_cast ht.trans_le htd
  have htdq : (t:ℚ) ≤ d := by exact_mod_cast htd
  have hpos : 0 < (t:ℚ)*((t:ℚ)+1) := by positivity
  have hpos' : 0 < (d:ℚ)*((d:ℚ)+1) := by positivity
  have hden : (t:ℚ)*((t:ℚ)+1) ≤ (d:ℚ)*((d:ℚ)+1) := by gcongr
  have inv : 1/((d:ℚ)*((d:ℚ)+1)) ≤ 1/((t:ℚ)*((t:ℚ)+1)) :=
    (div_le_div_iff₀ hpos' hpos).mpr (by simpa using hden)
  have hc : ((t-1:ℕ):ℚ)+1 = (t:ℚ) := by
    rw [Nat.cast_sub (by omega : 1≤t)]
    simp
  have h : part t + 1/((t:ℚ)*((t:ℚ)+1)) = part (t-1) := by
    unfold part
    rw [hc]
    field_simp [htq.ne',show (t:ℚ)+1≠0 by positivity]
  exact h ▸ add_le_add le_rfl inv

private theorem touched_gain (d : ℕ) (T : Multiset ℕ)
    (ht : ∀ t∈T, 0<t ∧ t≤d) :
    score T + (T.card:ℚ)*(1/((d:ℚ)*((d:ℚ)+1))) ≤ score (T.map (fun t => t-1)) := by
  induction T using Multiset.induction with
  | empty => simp [score]
  | cons t T ih =>
    have h := ht t (by simp)
    have hG := individual_gain h.1 h.2
    have hT := ih (fun x hx => ht x (by simp [hx]))
    rw [Multiset.map_cons,score_cons,score_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem score_mono_of_reduction {D E : Multiset ℕ} (h : Reduction D E) : score D ≤ score E := by
  obtain ⟨d,K,T,hd,rfl,hc,hT,rfl⟩ := h
  have h := touched_gain d T hT
  rw [hc] at h
  have hdq : 0 < (d:ℚ) := by exact_mod_cast hd
  have e : (d:ℚ)*(1/((d:ℚ)*((d:ℚ)+1)))=part d := by
    unfold part
    field_simp [hdq.ne',show (d:ℚ)+1≠0 by positivity]
  rw [e] at h
  rw [score_cons,score_add,score_add]
  linarith

private theorem score_terminal (D : Multiset ℕ) (h : ∀ t∈D, t=0) : score D=D.card := by
  induction D using Multiset.induction with
  | empty => simp [score]
  | cons t D ih =>
    have ht := h t (by simp)
    have hD := ih (fun x hx => h x (by simp [hx]))
    simp [score_cons,ht,hD,part,add_comm]

theorem residue_ge_score {D : Multiset ℕ} {r : ℕ} (h : CompleteReduction D r) :
    score D ≤ r := by
  induction h with
  | done D h => exact (score_terminal D h).le
  | step h _ hr => exact (score_mono_of_reduction h).trans hr

#print axioms residue_ge_score
end SlaterResidue

namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

private theorem residue_le_card {D : Multiset ℕ} {r : ℕ} (h : CompleteReduction D r) :
    r ≤ D.card := by
  induction h with
  | done _ _ => exact le_rfl
  | step h _ hr =>
    obtain ⟨d,K,T,_,rfl,_,_,rfl⟩ := h
    exact hr.trans (show (K+T.map (fun x => x-1)).card ≤ (d::ₘ (K+T)).card by simp)

private theorem max_subset_average {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℚ) (k : ℕ) (hk : k≤Fintype.card V) :
    ∃ S : Finset V, S.card=k ∧
      (k:ℚ)*(∑ v, w v) ≤ (Fintype.card V:ℚ)*(∑ v∈S, w v) := by
  classical
  let choices := (univ : Finset (Finset V)).filter (fun S => S.card=k)
  have hc : choices.Nonempty := by
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset V)) (by simpa using hk)
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨S,hS,maxS⟩ := Finset.exists_max_image choices (fun S => ∑ v∈S,w v) hc
  have hs : S.card=k := (mem_filter.mp hS).2
  let B := (univ : Finset V) \ S
  have point (x) (hx : x∈S) (y) (hy : y∈B) : w y ≤ w x := by
    have hn : y∉S := (mem_sdiff.mp hy).2
    have hne : y∉S.erase x := fun hy => hn (mem_of_mem_erase hy)
    let T := insert y (S.erase x)
    have hT : T.card=k := by
      rw [show T=insert y (S.erase x) from rfl,card_insert_of_notMem hne,card_erase_of_mem hx]
      have hp := card_pos.mpr ⟨x,hx⟩
      omega
    have hh := maxS T (mem_filter.mpr ⟨mem_univ _,hT⟩)
    have er := sum_erase_add (s:=S) w hx
    change (∑ v∈insert y (S.erase x),w v) ≤ ∑ v∈S,w v at hh
    rw [sum_insert hne] at hh
    linarith
  have avg : (S.card:ℚ)*(∑ v∈B,w v) ≤ (B.card:ℚ)*(∑ v∈S,w v) := by
    calc
      _ = ∑ _x∈S, ∑ y∈B,w y := by simp [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x∈S, ∑ _y∈B,w x := sum_le_sum (fun x hx =>
        sum_le_sum (fun y hy => point x hx y hy))
      _ = _ := by simp [sum_const,nsmul_eq_mul,Finset.mul_sum]
  have sb : (∑ v∈B,w v)+(∑ v∈S,w v) = ∑ v,w v := sum_sdiff (subset_univ S)
  have sbc : (S.card:ℚ)+(B.card:ℚ) = (Fintype.card V:ℚ) := by
    have hh : S.card+B.card=Fintype.card V := by
      change S.card + ((univ : Finset V) \ S).card=_
      rw [card_sdiff_of_subset (subset_univ S),card_univ]
      have := card_le_univ S
      omega
    exact_mod_cast hh
  refine ⟨S,hs,?_⟩
  rw [← hs,← sb,← sbc]
  nlinarith only [avg]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def degrees : Multiset ℕ := (univ : Finset V).val.map (fun v => G.degree v)

def SlaterWitness (S : Finset V) : Prop :=
  Fintype.card V ≤ ∑ v∈S, (G.degree v+1)

noncomputable def slaterNumber : ℕ := sInf {n | ∃ S : Finset V, S.card=n ∧ SlaterWitness G S}

/-- Every completed valid Havel–Hakimi trace certifies a residue at least as
large as the Slater number. -/
theorem normalized_63 [Nonempty V] {r : ℕ} (h : CompleteReduction (degrees G) r) :
    slaterNumber G ≤ r := by
  let w (v : V) : ℚ := (G.degree v:ℚ)+1
  have hpos (v : V) : 0<w v := by dsimp [w]; positivity
  have sumpos : 0<∑ v,w v := sum_pos (fun v _ => hpos v) univ_nonempty
  have ca := Finset.sq_sum_div_le_sum_sq_div (univ : Finset V) (fun _ => (1:ℚ))
    (g:=w) (fun i _ => hpos i)
  have ca' : (Fintype.card V:ℚ)^2 / (∑ v,w v) ≤ score (degrees G) := by
    have eqscore : score (degrees G) = ∑ v, (1:ℚ)/w v := by
      unfold score degrees
      rw [Multiset.map_map]
      rfl
    rw [eqscore]
    simpa only [one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] using ca
  have hb : (Fintype.card V:ℚ)^2 ≤ (r:ℚ)*(∑ v,w v) :=
    (div_le_iff₀ sumpos).mp (ca'.trans (residue_ge_score h))
  have hr : r≤Fintype.card V := by simpa [degrees] using residue_le_card h
  obtain ⟨S,hS,havg⟩ := max_subset_average w r hr
  have hn : 0 < (Fintype.card V:ℚ) := by exact_mod_cast Fintype.card_pos (α:=V)
  have hh : (Fintype.card V:ℚ) ≤ ∑ v∈S,w v := by
    have hl := hb.trans havg
    rw [pow_two] at hl
    exact le_of_mul_le_mul_left hl hn
  have sw : SlaterWitness G S := by
    unfold SlaterWitness
    exact_mod_cast (show (Fintype.card V:ℚ) ≤ (∑ v∈S, (↑(G.degree v+1):ℚ)) from by simpa [w] using hh)
  have le : slaterNumber G ≤ S.card := Nat.sInf_le
    (s:={n | ∃ T : Finset V, T.card=n ∧ SlaterWitness G T}) ⟨S,rfl,sw⟩
  exact hS ▸ le

#print axioms normalized_63
end SlaterResidue
