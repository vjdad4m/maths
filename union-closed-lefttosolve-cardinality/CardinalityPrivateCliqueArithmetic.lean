import CardinalityRankDensity
import Mathlib.Data.Nat.Choose.Sum

namespace UnionClosedBoundary
open Finset

/-- The reference mass of a rank of the cube in which each
coordinate is selected with weight one and omitted with weight two. -/
def cliqueRankMass (n s : ℕ) : ℤ := (2:ℤ)^(n-s)*(n.choose s:ℤ)

def cliquePrivateMissing (n s : ℕ) : ℤ := ((n-s).choose 2:ℕ)
def cliquePrivatePresent (n s : ℕ) : ℤ := (n.choose 2:ℤ)-cliquePrivateMissing n s
def cliquePrivateImbalance (n s : ℕ) : ℤ := (n.choose 2:ℤ)-2*cliquePrivateMissing n s

/-- The worst intrinsic score at a rank. When the imbalance is
negative, allow every gate; otherwise count only the forced gates. -/
def cliqueIntrinsicLower (n s : ℕ) : ℤ :=
  cliquePrivateImbalance n s *
    (cliquePrivatePresent n s + (if cliquePrivateImbalance n s<0 then (n:ℤ) else (s:ℤ))) -
    cliquePrivateMissing n s

private theorem clique_mass_full (n : ℕ) : (∑ s∈range (n+1),cliqueRankMass n s)=(3:ℤ)^n := by
  simpa only [cliqueRankMass,one_pow,one_mul,show (1:ℤ)+2=3 by decide] using
    (add_pow (1:ℤ) 2 n).symm

theorem clique_mass_truncated (n : ℕ) (hn : 2≤n) :
    (∑ s∈range (n-1),cliqueRankMass n s)=(3:ℤ)^n-(2*(n:ℤ)+1) := by
  have first := sum_range_succ (cliqueRankMass n) (n-1)
  rw [show n-1+1=n by omega] at first
  have all := clique_mass_full n
  rw [sum_range_succ,first] at all
  have p : n.choose (n-1)=n := by
    have s := Nat.choose_symm (show 1≤n by omega)
    simpa only [Nat.choose_one_right] using s
  have q : cliqueRankMass n (n-1)=2*(n:ℤ) := by
    simp only [cliqueRankMass,p,show n-(n-1)=1 by omega,pow_one]
  have r : cliqueRankMass n n=1 := by simp [cliqueRankMass]
  rw [q,r] at all
  omega

private theorem clique_choose_product (n s : ℕ) (hn : 2≤n) (hs : s≤n-2) :
    n.choose s * (n-s).choose 2 = n.choose 2 * (n-2).choose s := by
  have hh := Nat.choose_mul (n := n) (k := n-s) (s := 2) (show 2≤n-s by omega)
  rw [Nat.choose_symm (show s≤n by omega),show n-s-2=(n-2)-s by omega,Nat.choose_symm hs] at hh
  exact hh

theorem clique_missing_moment (n : ℕ) (hn : 2≤n) :
    (∑ s∈range (n-1),cliqueRankMass n s*cliquePrivateMissing n s)=
      4*(n.choose 2:ℤ)*(3:ℤ)^(n-2) := by
  have old := clique_mass_full (n-2)
  rw [show n-2+1=n-1 by omega] at old
  calc
    _ = ∑ s∈range (n-1),4*(n.choose 2:ℤ)*cliqueRankMass (n-2) s := by
      apply sum_congr rfl
      intro s ss
      have hs : s≤n-2 := by have := mem_range.mp ss; omega
      have p := clique_choose_product n s hn hs
      have exp : n-s=(n-2-s)+2 := by omega
      unfold cliqueRankMass cliquePrivateMissing
      have e : (n.choose s:ℤ)*((n-s).choose 2:ℤ) =
          (n.choose 2:ℤ)*((n-2).choose s:ℤ) := by exact_mod_cast p
      have ep : (2:ℤ)^(n-s)=(2:ℤ)^(n-2-s)*4 := by rw [exp,pow_add]; rfl
      rw [ep]
      calc
        _ = (2:ℤ)^(n-2-s)*4*((n.choose s:ℤ)*((n-s).choose 2:ℤ)) := by ring
        _ = _ := by rw [e]; ring
    _ = _ := by rw [←mul_sum,old]

theorem clique_balance_moment (n : ℕ) (hn : 2≤n) :
    (∑ s∈range (n-1),cliqueRankMass n s*cliquePrivateImbalance n s)=
      (n.choose 2:ℤ)*((3:ℤ)^(n-2)-(2*(n:ℤ)+1)) := by
  have split :
      (∑ s∈range (n-1),cliqueRankMass n s*cliquePrivateImbalance n s) =
      (∑ s∈range (n-1),cliqueRankMass n s)*(n.choose 2:ℤ)-
        2*(∑ s∈range (n-1),cliqueRankMass n s*cliquePrivateMissing n s) := by
    rw [sum_mul,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    unfold cliquePrivateImbalance
    ring
  rw [split,clique_mass_truncated n hn,clique_missing_moment n hn]
  have top : (3:ℤ)^n=(3:ℤ)^(n-2)*9 := by
    conv_lhs => rw [show n=(n-2)+2 by omega,pow_add]
    rfl
  rw [top]
  ring

private theorem clique_pow3_ordinary (n : ℕ) (hn : 4≤n) :
    2*n+1≤3^(n-2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 4+(a+1)-2=(4+a-2)+1 by omega,pow_succ]
    omega

private theorem clique_pow3_strong (n : ℕ) (hn : 9≤n) :
    10*(2*n+1)≤3^(n-2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 9+(a+1)-2=(9+a-2)+1 by omega,pow_succ]
    omega

theorem clique_ordinary_baseline (n : ℕ) (hn : 4≤n) :
    0≤∑ s∈range (n-1),cliqueRankMass n s*cliquePrivateImbalance n s := by
  rw [clique_balance_moment n (by omega)]
  have ho : 2*(n:ℤ)+1≤(3:ℤ)^(n-2) := by exact_mod_cast clique_pow3_ordinary n hn
  exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr ho)

private theorem clique_lower_bounded (n s : ℕ) :
    ( (n.choose 2:ℤ)+1 ) * cliquePrivateImbalance n s -
       ((n.choose 2:ℤ)+(n:ℤ)^2) ≤ 2*cliqueIntrinsicLower n s := by
  let p : ℤ := n.choose 2
  let b := cliquePrivateMissing n s
  let d := cliquePrivateImbalance n s
  have hd : d=p-2*b := rfl
  unfold cliqueIntrinsicLower cliquePrivatePresent
  change (p+1)*d-(p+(n:ℤ)^2) ≤
    2*(d*(p-b+(if d<0 then (n:ℤ) else (s:ℤ)))-b)
  split
  · have l := sq_nonneg (d+(n:ℤ))
    nlinarith
  · rename_i pos
    have m := mul_nonneg (show 0≤d from le_of_not_gt pos) (Int.natCast_nonneg s)
    have l := sq_nonneg d
    have r := sq_nonneg (n:ℤ)
    nlinarith

private theorem clique_choose_large (n : ℕ) (hn : 9≤n) :
    10*((n.choose 2:ℤ)+(n:ℤ)^2) ≤ ((n.choose 2:ℤ)+1)*(n.choose 2:ℤ) := by
  let p : ℤ := n.choose 2
  have twice : 2*p=(n:ℤ)*((n:ℤ)-1) := by
    have z := Nat.add_one_mul_choose_eq (n-1) 1
    rw [Nat.choose_one_right,show n-1+1=n by omega] at z
    have zi := congrArg (fun k : ℕ => (k:ℤ)) z
    simp only [Nat.cast_mul,Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at zi
    change (n:ℤ)*((n:ℤ)-1)=p*2 at zi
    omega
  have nine : (9:ℤ)≤(n:ℤ) := by exact_mod_cast hn
  have nn : (0:ℤ)≤(n:ℤ) := Int.natCast_nonneg n
  have nn9 : (0:ℤ)≤(n:ℤ)-9 := by omega
  have pn := mul_nonneg nn nn9
  have p4 : 4*(n:ℤ)≤p := by nlinarith only [twice,pn]
  have p3 : 3*(n:ℤ)≤p-9 := by omega
  have z := mul_le_mul p4 p3 (show (0:ℤ)≤3*(n:ℤ) by omega)
    (show 0≤p by positivity)
  change 10*(p+(n:ℤ)^2)≤(p+1)*p
  nlinarith

theorem clique_weighted_baseline (n : ℕ) (hn : 4≤n) :
    0≤∑ s∈range (n-1),cliqueRankMass n s*cliqueIntrinsicLower n s := by
  by_cases slim : n<9
  · have disj : n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    rcases disj with rfl|rfl|rfl|rfl|rfl <;> decide
  have large : 9≤n := by omega
  let p : ℤ := n.choose 2
  let Total := ∑ s∈range (n-1),cliqueRankMass n s*cliqueIntrinsicLower n s
  let D := ∑ s∈range (n-1),cliqueRankMass n s*cliquePrivateImbalance n s
  let M := ∑ s∈range (n-1),cliqueRankMass n s
  have term (s : ℕ) (_ : s∈range (n-1)) :
      cliqueRankMass n s*((p+1)*cliquePrivateImbalance n s-(p+(n:ℤ)^2)) ≤
        cliqueRankMass n s*(2*cliqueIntrinsicLower n s) :=
    Int.mul_le_mul_of_nonneg_left (clique_lower_bounded n s) (by unfold cliqueRankMass; positivity)
  have bound : (p+1)*D-(p+(n:ℤ)^2)*M ≤ 2*Total := by
    calc
      _ = ∑ s∈range (n-1),cliqueRankMass n s*((p+1)*cliquePrivateImbalance n s-(p+(n:ℤ)^2)) := by
        unfold D M
        rw [mul_sum,mul_sum,←sum_sub_distrib]
        apply sum_congr rfl
        intro s _
        ring
      _ ≤ ∑ s∈range (n-1),cliqueRankMass n s*(2*cliqueIntrinsicLower n s) := sum_le_sum term
      _ = _ := by
        unfold Total
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        ring
  have pp : 0≤p := Int.natCast_nonneg _
  have Mup : M≤(3:ℤ)^n := by rw [show M=_ from clique_mass_truncated n (by omega)]; omega
  have T := clique_pow3_strong n large
  have T' : 10*(2*(n:ℤ)+1)≤(3:ℤ)^(n-2) := by exact_mod_cast T
  have powEq : (3:ℤ)^n=9*(3:ℤ)^(n-2) := by
    conv_lhs => rw [show n=(n-2)+2 by omega,pow_add]
    ring
  have Dlow : p*(3:ℤ)^n≤10*D := by
    rw [show D=p*((3:ℤ)^(n-2)-(2*(n:ℤ)+1)) from clique_balance_moment n (by omega),powEq]
    have e := Int.mul_le_mul_of_nonneg_left T' pp
    nlinarith
  have wLarge : 10*(p+(n:ℤ)^2)≤(p+1)*p := clique_choose_large n large
  have comp : 0≤(p+1)*D-(p+(n:ℤ)^2)*M := by
    have a := Int.mul_le_mul_of_nonneg_left Mup (show 0≤p+(n:ℤ)^2 by positivity)
    have b := Int.mul_le_mul_of_nonneg_right wLarge (show 0≤(3:ℤ)^n by positivity)
    have c := Int.mul_le_mul_of_nonneg_left Dlow (show 0≤p+1 by omega)
    nlinarith
  change 0≤Total
  omega

theorem clique_private_imbalance_mono (n : ℕ) :
    Monotone (cliquePrivateImbalance n) := by
  intro a b ab
  have e := Nat.choose_le_choose 2 (Nat.sub_le_sub_left ab n)
  have ee : cliquePrivateMissing n b≤cliquePrivateMissing n a := by
    unfold cliquePrivateMissing
    exact_mod_cast e
  unfold cliquePrivateImbalance
  omega

theorem clique_intrinsic_lower_sign (n s : ℕ) (hn : 4≤n) :
    cliqueIntrinsicLower n s<0 ↔ cliquePrivateImbalance n s≤0 := by
  let p : ℤ := n.choose 2
  let b := cliquePrivateMissing n s
  let d := cliquePrivateImbalance n s
  have bb : 0≤b := by unfold b cliquePrivateMissing; positivity
  have pp : 0<p := by
    have z := Nat.choose_pos (show 2≤n by omega)
    dsimp [p]
    exact_mod_cast z
  have ba : b≤p := by
    have z := Nat.choose_le_choose 2 (Nat.sub_le n s)
    dsimp [b,cliquePrivateMissing,p]
    exact_mod_cast z
  have hd : d=p-2*b := rfl
  change d*(p-b+(if d<0 then (n:ℤ) else (s:ℤ)))-b<0 ↔ d≤0
  by_cases neg : d<0
  · rw [if_pos neg]
    have u := mul_nonpos_of_nonpos_of_nonneg neg.le (show 0≤p-b+(n:ℤ) by omega)
    omega
  · rw [if_neg neg]
    by_cases z : d=0
    · simp only [z,zero_mul,zero_sub]
      omega
    · have d1 : 1≤d := by omega
      have mul := Int.mul_le_mul_of_nonneg_right d1 (show 0≤p-b+(s:ℤ) by omega)
      omega

#print axioms clique_ordinary_baseline
#print axioms clique_weighted_baseline
end UnionClosedBoundary
