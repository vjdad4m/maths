import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Multiset.Replicate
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

namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

/-- A compressed degree sequence with n entries, k of degree d, and
all other entries of degree d-1. The d=0 case is the all-zero sequence. -/
def bscore (d n k : ℕ) : ℚ :=
  if d=0 then (n:ℚ) else (k:ℚ)/((d:ℚ)+1)+((n-k:ℕ):ℚ)/(d:ℚ)

private theorem bscore_mul {d n k : ℕ} (hd : 0<d) (hk : k≤n) :
    (d:ℚ)*bscore d n k = (n:ℚ)-(k:ℚ)/((d:ℚ)+1) := by
  have hdq : 0 < (d:ℚ) := by exact_mod_cast hd
  rw [bscore,if_neg hd.ne',Nat.cast_sub hk]
  field_simp [hdq.ne',show (d:ℚ)+1≠0 by positivity]
  ring

/-- If all d touched entries have the largest degree, no potential is lost
or gained. -/
private theorem balanced_high_score {d n k : ℕ} (hd : 0<d) (hk : k≤n) (hlt : d+1≤k) :
    bscore d (n-1) (k-(d+1))=bscore d n k := by
  have hdq : 0 < (d:ℚ) := by exact_mod_cast hd
  have hk' : k-(d+1)≤n-1 := by omega
  apply mul_left_cancel₀ hdq.ne'
  rw [bscore_mul hd hk, bscore_mul hd hk',Nat.cast_sub (by omega : 1≤n),
    Nat.cast_sub hlt,Nat.cast_add,Nat.cast_one]
  field_simp [show (d:ℚ)+1≠0 by positivity]
  ring

private theorem no_one_high_when_multiple {d n k R : ℕ}
    (hd : 0<d) (hk : 0<k) (he : Even (n*(d-1)+k)) (hn : n=d*R) : 2≤k := by
  by_contra! h
  have hk' : k=1 := by omega
  have even_prod : Even (n*(d-1)) := by
    by_cases hdiv : d%2=0
    · have hde : Even d := ⟨d/2,by omega⟩
      rw [hn]
      exact (hde.mul_right R).mul_right (d-1)
    · have hde : Even (d-1) := ⟨(d-1)/2,by omega⟩
      exact hde.mul_left n
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := even_prod
  omega

/-- When the maximum degree drops, the potential may rise, but it does not
cross an integer upper bound. Even degree sum is essential in the tight case. -/
private theorem balanced_low_bound {d n k R : ℕ} (hd : 2≤d) (hn : d<n)
    (hk : 0<k) (hkd : k≤d) (he : Even (n*(d-1)+k))
    (hR : bscore d n k ≤ R) :
    bscore (d-1) (n-1) ((k-1)+(n-d-1)) ≤ R := by
  have hdq : 0<(d:ℚ) := by exact_mod_cast (show 0<d by omega)
  have hd1q : 0<((d-1:ℕ):ℚ) := by exact_mod_cast (show 0<d-1 by omega)
  have hkq : (k:ℚ) ≤ d := by exact_mod_cast hkd
  have ha := mul_le_mul_of_nonneg_left hR hdq.le
  rw [bscore_mul (by omega : 0<d) (by omega : k≤n)] at ha
  have frac : (k:ℚ)/((d:ℚ)+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hnR : n≤d*R := by
    have hh : (n:ℚ) < (d:ℚ)*(R:ℚ)+1 := by linarith
    have hh' : n<d*R+1 := by exact_mod_cast hh
    omega
  let L := d-k+1
  let K := (k-1)+(n-d-1)
  have hNK : n-1=K+L := by dsimp [K,L]; omega
  have hK : K≤n-1 := by omega
  have hL : n-1-K=L := by omega
  have hkEval :
      (d:ℚ)*bscore (d-1) (n-1) K = ((n-1:ℕ):ℚ)+(L:ℚ)/((d-1:ℕ):ℚ) := by
    have hdCast : ((d-1:ℕ):ℚ)+1=(d:ℚ) := by
      rw [Nat.cast_sub (by omega : 1≤d)]
      simp
    have hCast : ((n-1:ℕ):ℚ)=(K:ℚ)+(L:ℚ) := by exact_mod_cast hNK
    rw [bscore,if_neg (by omega : d-1≠0),hL,hdCast,hCast]
    rw [Nat.cast_sub (by omega : 1≤d)]
    field_simp [hdq.ne',show (d:ℚ)-1≠0 by linarith]
    ring
  have hc : ((n-1:ℕ):ℚ)+(L:ℚ)/((d-1:ℕ):ℚ) ≤ (d:ℚ)*(R:ℚ) := by
    by_cases e : n=d*R
    · have hk2 := no_one_high_when_multiple (by omega : 0<d) hk he e
      have hLa : L≤d-1 := by dsimp [L]; omega
      have hLq : (L:ℚ)/((d-1:ℕ):ℚ)≤1 :=
        (div_le_iff₀ hd1q).mpr (by simpa using (show (L:ℚ)≤((d-1:ℕ):ℚ) by exact_mod_cast hLa))
      have hnq : (n:ℚ)=(d:ℚ)*(R:ℚ) := by exact_mod_cast e
      rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
      linarith
    · have hn' : n+1≤d*R := by omega
      have hnq : (n:ℚ)+1≤(d:ℚ)*(R:ℚ) := by exact_mod_cast hn'
      have hL2 : L≤2*(d-1) := by dsimp [L]; omega
      have hLq : (L:ℚ)/((d-1:ℕ):ℚ)≤2 :=
        (div_le_iff₀ hd1q).mpr (by exact_mod_cast hL2)
      rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
      linarith
  apply le_of_mul_le_mul_left ?_ hdq
  rw [hkEval]
  exact hc

/-- Complete sorted Havel–Hakimi reduction on an almost-regular state.
The zero-high normalization changes only the presentation, not any degree. -/
inductive BalancedTrace : ℕ → ℕ → ℕ → ℕ → Prop
  | zero (n k : ℕ) (hk : k≤n) : BalancedTrace 0 n k n
  | normalize (d n r : ℕ) (rest : BalancedTrace d n n r) : BalancedTrace (d+1) n 0 r
  | high {d n k r : ℕ} (hd : 0<d) (hk : k≤n) (many : d+1≤k)
      (rest : BalancedTrace d (n-1) (k-(d+1)) r) : BalancedTrace d n k r
  | low {d n k r : ℕ} (hd : 2≤d) (hn : d<n) (hk : 0<k) (hkd : k≤d)
      (he : Even (n*(d-1)+k))
      (rest : BalancedTrace (d-1) (n-1) ((k-1)+(n-d-1)) r) : BalancedTrace d n k r

private theorem bscore_normalize (d n : ℕ) : bscore (d+1) n 0 = bscore d n n := by
  by_cases e : d=0
  · subst d; simp [bscore]
  · simp [bscore,e,Nat.cast_add]

theorem balanced_residue_upper {d n k r R : ℕ} (trace : BalancedTrace d n k r)
    (h : bscore d n k ≤ R) : r≤R := by
  induction trace with
  | zero n k hk =>
    simpa [bscore] using h
  | normalize d n r rest ih =>
    exact ih ((bscore_normalize d n) ▸ h)
  | high hd hk many rest ih =>
    exact ih ((balanced_high_score hd hk many).symm ▸ h)
  | low hd hn hk hkd he rest ih =>
    exact ih (balanced_low_bound hd hn hk hkd he h)

#print axioms balanced_residue_upper
end SlaterResidue

namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

def Admissible (d n k : ℕ) : Prop :=
  0<n ∧ k≤n ∧ d≤n ∧ (0<k → d<n) ∧ (d≠0 → Even (n*(d-1)+k))

private theorem even_drop_two {a b d : ℕ} (h : Even a) (e : a=b+2*d) : Even b := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u-d,by omega⟩

private theorem high_even {d n k : ℕ} (hd : 0<d) (hn : 0<n) (hk : d+1≤k)
    (h : Even (n*(d-1)+k)) :
    Even ((n-1)*(d-1)+(k-(d+1))) := by
  apply even_drop_two (d:=d) h
  have en : n*(d-1) = (n-1)*(d-1)+(d-1) := by
    calc
      _ = ((n-1)+1)*(d-1) := by rw [Nat.sub_add_cancel (by omega : 1≤n)]
      _ = _ := by rw [Nat.add_mul,one_mul]
  omega

private theorem low_even {d n k : ℕ} (hd : 2≤d) (hn : d<n) (hk : 0<k)
    (h : Even (n*(d-1)+k)) :
    Even ((n-1)*(d-1-1)+((k-1)+(n-d-1))) := by
  apply even_drop_two (d:=d) h
  have en : n*(d-1) = (n-1)*(d-1)+(d-1) := by
    calc
      _ = ((n-1)+1)*(d-1) := by rw [Nat.sub_add_cancel (by omega : 1≤n)]
      _ = _ := by rw [Nat.add_mul,one_mul]
  have ed : (n-1)*(d-1)=(n-1)*(d-1-1)+(n-1) := by
    calc
      _ = (n-1)*((d-1-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1≤d-1)]
      _ = _ := by rw [Nat.mul_add,mul_one]
  omega

theorem exists_balanced_trace (d n k : ℕ) (h : Admissible d n k) :
    ∃ r, BalancedTrace d n k r := by
  obtain ⟨hn,hk,hd,hd',he⟩ := h
  by_cases dz : d=0
  · subst d; exact ⟨n,.zero n k hk⟩
  · by_cases kz : k=0
    · subst k
      have eh : (d-1)+1=d := by omega
      have ha : Admissible (d-1) n n := by
        refine ⟨hn,le_rfl,by omega,by omega,?_⟩
        intro dp
        have e : n*((d-1)-1)+n = n*(d-1)+0 := by
          calc
            _ = n*(((d-1)-1)+1) := by rw [Nat.mul_add,mul_one]
            _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤d-1),add_zero]
        rw [e]
        exact he dz
      obtain ⟨r,hr⟩ := exists_balanced_trace (d-1) n n ha
      exact ⟨r,eh ▸ BalancedTrace.normalize (d-1) n r hr⟩
    · have hp : 0<d := by omega
      have kp : 0<k := by omega
      by_cases many : d+1≤k
      · have ha : Admissible d (n-1) (k-(d+1)) :=
          ⟨by omega,by omega,by omega,by omega,fun _ => high_even hp hn many (he dz)⟩
        obtain ⟨r,hr⟩ := exists_balanced_trace d (n-1) (k-(d+1)) ha
        exact ⟨r,.high hp hk many hr⟩
      · have hd2 : 2≤d := by
          by_contra! h
          have e : d=1 := by omega
          have f : k=1 := by omega
          have hh := he dz
          rw [e,f] at hh
          simp at hh
        have hdn := hd' kp
        have ha : Admissible (d-1) (n-1) ((k-1)+(n-d-1)) :=
          ⟨by omega,by omega,by omega,by omega,fun _ => low_even hd2 hdn kp (he dz)⟩
        obtain ⟨r,hr⟩ := exists_balanced_trace (d-1) (n-1) ((k-1)+(n-d-1)) ha
        exact ⟨r,.low hd2 hdn kp (by omega) (he dz) hr⟩
termination_by n+d
decreasing_by all_goals omega

#print axioms exists_balanced_trace
end SlaterResidue

namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

def bdegrees (d n k : ℕ) : Multiset ℕ :=
  Multiset.replicate k d + Multiset.replicate (n-k) (d-1)

def SortedReduction (D E : Multiset ℕ) : Prop :=
  ∃ (d : ℕ) (K T : Multiset ℕ), 0<d ∧ D=d::ₘ (K+T) ∧ T.card=d ∧
    (∀ t∈T, 0<t ∧ t≤d) ∧ E=K+T.map (fun t => t-1) ∧
    (∀ z∈K, z≤d) ∧ ∀ z∈K, ∀ t∈T, z≤t

inductive SortedTrace : Multiset ℕ → ℕ → Prop
  | done {D : Multiset ℕ} (h : ∀ d∈D,d=0) : SortedTrace D D.card
  | step {D E : Multiset ℕ} {r : ℕ} (h : SortedReduction D E)
      (rest : SortedTrace E r) : SortedTrace D r

theorem SortedTrace.relax {D : Multiset ℕ} {r : ℕ} (h : SortedTrace D r) :
    CompleteReduction D r := by
  induction h with
  | done he => exact .done _ he
  | step h _ hr =>
    obtain ⟨d,K,T,hd,hD,hcard,ht,hE,_,_⟩ := h
    exact .step ⟨d,K,T,hd,hD,hcard,ht,hE⟩ hr

private theorem high_sorted {d n k : ℕ} (hd : 0<d) (hk : k≤n) (hm : d+1≤k) :
    SortedReduction (bdegrees d n k) (bdegrees d (n-1) (k-(d+1))) := by
  let K := Multiset.replicate (k-(d+1)) d + Multiset.replicate (n-k) (d-1)
  let T := Multiset.replicate d d
  have key (z : ℕ) (hz : z∈K) : z≤d := by
    change z ∈ Multiset.replicate (k-(d+1)) d + Multiset.replicate (n-k) (d-1) at hz
    rcases Multiset.mem_add.mp hz with h|h
    · have h' := Multiset.eq_of_mem_replicate h
      omega
    · have h' := Multiset.eq_of_mem_replicate h
      omega
  refine ⟨d,K,T,hd,?_,by simp [T],?_,?_,key,?_⟩
  · ext a
    simp only [bdegrees,K,T,Multiset.count_add,Multiset.count_cons,Multiset.count_replicate]
    split_ifs <;> omega
  · intro t h
    have e : t=d := Multiset.eq_of_mem_replicate h
    omega
  · ext a
    simp only [bdegrees,K,T,Multiset.map_replicate,Multiset.count_add,Multiset.count_replicate]
    split_ifs <;> omega
  · intro z hz t ht
    have e : t=d := Multiset.eq_of_mem_replicate ht
    exact e.symm ▸ key z hz

private theorem low_sorted {d n k : ℕ} (hd : 2≤d) (hn : d<n) (hk : 0<k) (hm : k≤d) :
    SortedReduction (bdegrees d n k) (bdegrees (d-1) (n-1) ((k-1)+(n-d-1))) := by
  let K := Multiset.replicate (n-d-1) (d-1)
  let T := Multiset.replicate (k-1) d + Multiset.replicate (d-k+1) (d-1)
  have kt (t : ℕ) (ht : t∈T) : t=d ∨ t=d-1 := by
    rcases Multiset.mem_add.mp ht with a|b
    · exact Or.inl (Multiset.eq_of_mem_replicate a)
    · exact Or.inr (Multiset.eq_of_mem_replicate b)
  refine ⟨d,K,T,by omega,?_,?_,?_,?_,?_,?_⟩
  · ext a
    simp only [bdegrees,K,T,Multiset.count_add,Multiset.count_cons,Multiset.count_replicate]
    split_ifs <;> omega
  · simp [T]
    omega
  · intro t h
    rcases kt t h with e|e <;> omega
  · ext a
    simp only [bdegrees,K,T,Multiset.map_add,Multiset.map_replicate,Multiset.count_add,Multiset.count_replicate]
    split_ifs <;> omega
  · intro z h
    have h' : z=d-1 := Multiset.eq_of_mem_replicate h
    omega
  · intro z hz t ht
    have h' : z=d-1 := Multiset.eq_of_mem_replicate hz
    rcases kt t ht with e|e <;> omega

theorem BalancedTrace.sorted {d n k r : ℕ} (h : BalancedTrace d n k r) :
    SortedTrace (bdegrees d n k) r := by
  induction h with
  | zero n k hk =>
    have h : (bdegrees 0 n k).card=n := by
      simp [bdegrees]
      omega
    have all : bdegrees 0 n k = Multiset.replicate n 0 := by
      rw [bdegrees,Nat.zero_sub,← Multiset.replicate_add]
      congr 1
      omega
    have hz : ∀ t∈bdegrees 0 n k, t=0 := by
      intro t ht
      rw [all] at ht
      exact Multiset.eq_of_mem_replicate ht
    exact Eq.mp (congrArg (fun q => SortedTrace (bdegrees 0 n k) q) h) (SortedTrace.done hz)
  | normalize d n r rest ih =>
    simpa [bdegrees] using ih
  | high hd hk many rest ih =>
    exact .step (high_sorted hd hk many) ih
  | low hd hn hk hm he rest ih =>
    exact .step (low_sorted hd hn hk hm) ih

#print axioms BalancedTrace.sorted
end SlaterResidue

namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

private theorem ceiling_budget (n d : ℕ) : n≤((n+d)/(d+1))*(d+1) := by
  have hd : (n+d)%(d+1) < d+1 := Nat.mod_lt _ (by omega)
  have he := Nat.mod_add_div (n+d) (d+1)
  rw [Nat.mul_comm (d+1)] at he
  omega

private theorem ceiling_min {n d k : ℕ} (h : n≤k*(d+1)) : (n+d)/(d+1)≤k := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.succ_mul]
  omega

/-- Both regular invariants equal the ceiling of order divided by degree
plus one. A sorted trace exists and is checked alongside the exact value. -/
theorem regular_residue_eq_slater
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hreg : ∀ v, G.degree v=d) :
    ∃ r : ℕ, SortedTrace (degrees G) r ∧ r=slaterNumber G ∧
      r=(Fintype.card V+d)/(d+1) := by
  let n := Fintype.card V
  have hn : 0<n := Fintype.card_pos
  obtain ⟨v⟩ := ‹Nonempty V›
  have hd : d<n := (hreg v) ▸ G.degree_lt_card_verts v
  have he : Even (n*d) := by
    refine ⟨G.edgeFinset.card,?_⟩
    have h := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg] at h
    simp only [sum_const_nat,card_univ] at h
    change n*d = _ at h
    omega
  have admissible : Admissible d n n := by
    refine ⟨hn,le_rfl,hd.le,fun _ => hd,?_⟩
    intro dz
    have h : n*(d-1)+n=n*d := by
      calc
        _ = n*((d-1)+1) := by rw [Nat.mul_add,mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤d)]
    rw [h]
    exact he
  obtain ⟨r,trace⟩ := exists_balanced_trace d n n admissible
  have ed : degrees G = bdegrees d n n := by
    unfold degrees
    have hdg : (fun v : V => G.degree v) = (fun _ : V => d) := funext hreg
    rw [hdg]
    simp [bdegrees,n]
  have sorted : SortedTrace (degrees G) r := ed.symm ▸ trace.sorted
  let R := (n+d)/(d+1)
  have b : bscore d n n ≤ R := by
    have h : (n:ℚ)≤(R:ℚ)*((d:ℚ)+1) := by exact_mod_cast ceiling_budget n d
    have hp : (0:ℚ)<(d:ℚ)+1 := by positivity
    have hc : bscore d n n=(n:ℚ)/((d:ℚ)+1) := by
      by_cases z : d=0 <;> simp [bscore,z]
    rw [hc]
    exact (div_le_iff₀ hp).mpr h
  have hr := balanced_residue_upper trace b
  have hs := normalized_63 G sorted.relax
  let A : Set ℕ := {s | ∃ T : Finset V,T.card=s ∧ SlaterWitness G T}
  have hw : n∈A := by
    refine ⟨univ,card_univ,?_⟩
    unfold SlaterWitness
    simp_rw [hreg]
    simp only [sum_const_nat,card_univ]
    have hn' := Nat.mul_le_mul_left n (show 1≤d+1 by omega)
    simpa [n] using hn'
  obtain ⟨S,hS,hW⟩ := Nat.sInf_mem (s:=A) ⟨n,hw⟩
  change S.card=slaterNumber G at hS
  have hW' : n≤S.card*(d+1) := by
    unfold SlaterWitness at hW
    simp_rw [hreg] at hW
    simpa [n,sum_const_nat] using hW
  have hmin : R≤slaterNumber G := hS ▸ ceiling_min hW'
  exact ⟨r,sorted,by omega,by change r=R; omega⟩

#print axioms regular_residue_eq_slater
end SlaterResidue

namespace SlaterResidue
open Finset SimpleGraph
open scoped Classical

private def highCount (D : Multiset ℕ) (x : ℕ) : ℕ :=
  (D.filter (fun v => x≤v)).card

private theorem highCount_succ (D : Multiset ℕ) (x : ℕ) :
    highCount D x=D.count x+highCount D (x+1) := by
  induction D using Multiset.induction with
  | empty => simp [highCount]
  | cons a D ih =>
    by_cases h : a=x
    · subst a
      simp only [highCount,Multiset.filter_cons_of_pos _ (le_rfl : x≤x),
        Multiset.filter_cons_of_neg _ (by omega : ¬x+1≤x),
        Multiset.card_cons,Multiset.count_cons_self]
      change highCount D x+1=D.count x+1+highCount D (x+1)
      omega
    · by_cases hh : x+1≤a
      · have hb : x≤a := by omega
        simp only [highCount,Multiset.filter_cons_of_pos _ hb,Multiset.filter_cons_of_pos _ hh,
          Multiset.card_cons,Multiset.count_cons_of_ne (Ne.symm h)]
        change highCount D x+1=D.count x+(highCount D (x+1)+1)
        omega
      · have hb : ¬x≤a := by omega
        simp only [highCount,Multiset.filter_cons_of_neg _ hb,Multiset.filter_cons_of_neg _ hh,
          Multiset.count_cons_of_ne (Ne.symm h)]
        exact ih

private theorem highCount_halves (K T : Multiset ℕ)
    (part : ∀ z∈K, ∀ t∈T,z≤t) (x : ℕ) :
    highCount T x=min T.card (highCount (K+T) x) := by
  have hadd : highCount (K+T) x=highCount K x+highCount T x := by
    simp [highCount,Multiset.filter_add]
  by_cases h : ∃ z∈K,x≤z
  · obtain ⟨z,hz,hxz⟩ := h
    have hh : highCount T x=T.card := by
      unfold highCount
      rw [Multiset.filter_eq_self.mpr (fun t ht => hxz.trans (part z hz t ht))]
    rw [hadd,hh,min_eq_left]
    omega
  · have no : highCount K x=0 := by
      unfold highCount
      rw [Multiset.filter_eq_nil.mpr (fun z hz hzx => h ⟨z,hz,hzx⟩)]
      simp
    rw [hadd,no,zero_add,min_eq_right]
    exact Multiset.card_le_card (Multiset.filter_le _ _)

private theorem largest_unique {D E F : Multiset ℕ} (a : SortedReduction D E)
    (b : SortedReduction D F) : E=F := by
  obtain ⟨d,K,T,_,hD,hT,ht,hE,hK,hstep⟩ := a
  obtain ⟨e,L,U,_,hD',hU,hu,hF,hL,hstep'⟩ := b
  have maxD (x : ℕ) (hx : x∈D) : x≤d := by
    rw [hD] at hx
    rcases Multiset.mem_cons.mp hx with e|hh
    · omega
    · rcases Multiset.mem_add.mp hh with h|h
      · exact hK _ h
      · exact (ht _ h).2
  have maxD' (x : ℕ) (hx : x∈D) : x≤e := by
    rw [hD'] at hx
    rcases Multiset.mem_cons.mp hx with e|hh
    · omega
    · rcases Multiset.mem_add.mp hh with h|h
      · exact hL _ h
      · exact (hu _ h).2
  have de : d=e := le_antisymm (maxD' d (hD.symm ▸ Multiset.mem_cons_self _ _))
    (maxD e (hD'.symm ▸ Multiset.mem_cons_self _ _))
  rw [← de] at hD' hU
  have rest : K+T=L+U := (Multiset.cons_inj_right d).mp (hD.symm.trans hD')
  have up : ∀ x, highCount T x=highCount U x := by
    intro x
    rw [highCount_halves K T hstep,highCount_halves L U hstep',hT,hU,rest]
  have te : T=U := by
    ext x
    have h1 := highCount_succ T x
    have h2 := highCount_succ U x
    have h3 := up x
    have h4 := up (x+1)
    omega
  subst U
  have ke : K=L := add_right_cancel rest
  subst L
  exact hE.trans hF.symm

theorem SortedTrace.unique {D : Multiset ℕ} {r s : ℕ} (h : SortedTrace D r)
    (h' : SortedTrace D s) : r=s := by
  induction h generalizing s with
  | done dz =>
    cases h' with
    | done => rfl
    | step hs _ =>
      obtain ⟨d,K,T,hd,hD,_⟩ := hs
      have h := dz d (hD.symm ▸ Multiset.mem_cons_self _ _)
      omega
  | step hstep _ ih =>
    cases h' with
    | done dz =>
      obtain ⟨d,K,T,hd,hD,_⟩ := hstep
      have h := dz d (hD.symm ▸ Multiset.mem_cons_self _ _)
      omega
    | step hn hh =>
      have e := largest_unique hstep hn
      exact ih (e.symm ▸ hh)

theorem normalized_121
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hreg : ∀ v, G.degree v=d) {r : ℕ} (hrs : SortedTrace (degrees G) r) :
    r=slaterNumber G := by
  obtain ⟨s,hs,sr,_⟩ := regular_residue_eq_slater G d hreg
  exact (hrs.unique hs).trans sr

#print axioms SortedTrace.unique
#print axioms normalized_121
end SlaterResidue

namespace SlaterResidue
open Finset SimpleGraph

private theorem score_replicate (n d : ℕ) :
    score (Multiset.replicate n d)=(n:ℚ)*part d := by
  simp [score,nsmul_eq_mul]

private theorem bscore_eq_score {d n k : ℕ} (hk : k≤n) :
    bscore d n k = score (bdegrees d n k) := by
  rw [bdegrees,score_add,score_replicate,score_replicate]
  by_cases e : d=0
  · subst d
    simp only [bscore,Nat.zero_sub,part,Nat.cast_zero,zero_add,div_one,mul_one,if_true]
    exact_mod_cast (show n=k+(n-k) by omega)
  · have dcast : ((d-1:ℕ):ℚ)+1=(d:ℚ) := by
      rw [Nat.cast_sub (by omega : 1≤d)]
      simp
    rw [bscore,if_neg e,part,part,dcast]
    ring

/-- An almost-regular residue is the least integer above the harmonic
potential. This specification uses no floor or rounding conventions. -/
theorem balanced_residue_is_ceiling {d n k r : ℕ} (trace : BalancedTrace d n k r) :
    bscore d n k ≤ r ∧ ∀ R : ℕ, bscore d n k ≤ R → r≤R := by
  have hk : k≤n := by cases trace <;> omega
  refine ⟨?_,fun R h => balanced_residue_upper trace h⟩
  rw [bscore_eq_score hk]
  exact residue_ge_score trace.sorted.relax

#print axioms balanced_residue_is_ceiling
end SlaterResidue
