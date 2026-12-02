import AllColorTriameter
import SetRainbowSharpness
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Ring

namespace TreeTriameter.SetLabels
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def paintOne (i : ℕ) : Finset (Fin 1) :=
  if i%3=0 then {0} else ∅

private theorem validOne (m : ℕ) :
    DegreeTwoRainbow.Rainbow (pathGraph (3*m+1)) (fun v=>paintOne v.val) := by
  intro (x : Fin (3*m+1)) white j
  have E : x.val%3≠0 := by intro e; simp [paintOne,e] at white
  have lo : 0<x.val := by omega
  have hi : x.val+1<3*m+1 := by have H := x.isLt; omega
  have J : j=0 := Subsingleton.elim _ _
  subst j
  by_cases q : x.val%3=1
  · let l : Fin (3*m+1) := ⟨x.val-1,by omega⟩
    have H : l.val%3=0 := by dsimp [l]; omega
    exact ⟨l,pathGraph_adj.mpr (.inr (by dsimp [l]; omega)),by simp [paintOne,H]⟩
  · let r : Fin (3*m+1) := ⟨x.val+1,hi⟩
    have H : r.val%3=0 := by dsimp [r]; omega
    exact ⟨r,pathGraph_adj.mpr (.inl rfl),by simp [paintOne,H]⟩

private theorem massOne (m : ℕ) :
    (∑ i : Fin (3*m+1),(paintOne i.val).card)=m+1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>(paintOne i).card)]
  induction m with
  | zero => decide
  | succ n ih =>
    have H : 3*(n+1)+1=(3*n+1)+1+1+1 := by omega
    rw [H,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    have a : (3*n+1)%3=1 := by omega
    have b : (3*n+1+1)%3=2 := by omega
    have c : (3*n+1+1+1)%3=0 := by omega
    simp [paintOne,a,b,c]

private def paintTwo (i : ℕ) : Finset (Fin 2) :=
  if i%4=0 then {0} else if i%4=2 then {1} else ∅

private theorem validTwo (m : ℕ) :
    DegreeTwoRainbow.Rainbow (pathGraph (2*m+1)) (fun v=>paintTwo v.val) := by
  intro (x : Fin (2*m+1)) white j
  have h0 : x.val%4≠0 := by intro e; simp [paintTwo,e] at white
  have h2 : x.val%4≠2 := by intro e; simp [paintTwo,e,h0] at white
  have hx0 : 0<x.val := by omega
  have hxn : x.val+1<2*m+1 := by have H:=x.isLt; omega
  let l : Fin (2*m+1) := ⟨x.val-1,by have H:=x.isLt; omega⟩
  let r : Fin (2*m+1) := ⟨x.val+1,hxn⟩
  have el : (pathGraph (2*m+1)).Adj x l := pathGraph_adj.mpr (.inr (by dsimp [l]; omega))
  have er : (pathGraph (2*m+1)).Adj x r := pathGraph_adj.mpr (.inl rfl)
  by_cases q : x.val%4=1
  · have L : l.val%4=0 := by dsimp [l]; omega
    have R : r.val%4=2 := by dsimp [r]; omega
    fin_cases j
    · exact ⟨l,el,by simp [paintTwo,L]⟩
    · exact ⟨r,er,by simp [paintTwo,R]⟩
  · have L : l.val%4=2 := by dsimp [l]; omega
    have R : r.val%4=0 := by dsimp [r]; omega
    fin_cases j
    · exact ⟨r,er,by simp [paintTwo,R]⟩
    · exact ⟨l,el,by simp [paintTwo,L]⟩

private theorem massTwo (m : ℕ) :
    (∑ i : Fin (2*m+1),(paintTwo i.val).card)=m+1 := by
  have weight (i : ℕ) : (paintTwo i).card=(if i%2=0 then 1 else 0) := by
    unfold paintTwo
    by_cases q : i%4=0
    · have h : i%2=0 := by omega
      simp [q,h]
    · by_cases s : i%4=2
      · have h : i%2=0 := by omega
        simp [q,s,h]
      · have h : i%2≠0 := by omega
        simp [q,s,h]
  rw [Fin.sum_univ_eq_sum_range (fun i=>(paintTwo i).card)]
  simp_rw [weight]
  induction m with
  | zero => decide
  | succ n ih =>
    have H : 2*(n+1)+1=(2*n+1)+1+1 := by omega
    rw [H,sum_range_succ,sum_range_succ,ih]
    have a : (2*n+1)%2=1 := by omega
    have b : (2*n+1+1)%2=0 := by omega
    simp [a,b]

private theorem rise {n : ℕ} {a b : Fin n} (p : (pathGraph n).Walk a b) :
    b.val≤a.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    rcases pathGraph_adj.mp e with d|d <;> simp only [Walk.length_cons] <;> omega

private theorem lower {n : ℕ} (a b : Fin (n+1)) :
    b.val-a.val≤(pathGraph (n+1)).dist a b := by
  obtain ⟨p,h⟩ := (pathGraph_connected n).exists_walk_length_eq_dist a b
  have E := rise p
  omega

private theorem path_distance_sum_lower_any (n : ℕ) (u : Fin (n+1)) :
    2*n≤(pathGraph (n+1)).dist 0 u+(pathGraph (n+1)).dist u (Fin.last n)+
      (pathGraph (n+1)).dist (Fin.last n) 0 := by
  let G := pathGraph (n+1)
  have A := lower 0 u
  have B := lower u (Fin.last n)
  have C := lower 0 (Fin.last n)
  rw [show G.dist 0 (Fin.last n)=G.dist (Fin.last n) 0 from dist_comm] at C
  have U : u.val≤n := by have h := u.isLt; omega
  simp only [Fin.val_zero,Fin.val_last,Nat.sub_zero] at A B C
  change n≤(pathGraph (n+1)).dist (Fin.last n) 0 at C
  omega

def SmallerFails (k p q : ℕ) : Prop :=
  ∃ (n : ℕ) (a b c : Fin (n+1)) (f : Fin (n+1)→Finset (Fin k)),
      (pathGraph (n+1)).IsAcyclic ∧ a≠b ∧ b≠c ∧ a≠c ∧
      DegreeTwoRainbow.Rainbow (pathGraph (n+1)) f ∧
      p*(∑ i,(f i).card)<q*((pathGraph (n+1)).dist a b+
        (pathGraph (n+1)).dist b c+(pathGraph (n+1)).dist c a)

private theorem from_periodic {k d p q : ℕ} (D : 0<d) (lt : p<2*d*q)
    (paint : ∀ m : ℕ, Fin (d*m+1)→Finset (Fin k))
    (valid : ∀ m,DegreeTwoRainbow.Rainbow (pathGraph (d*m+1)) (paint m))
    (mass : ∀ m,(∑ i,((paint m) i).card)=m+1) :
    SmallerFails k p q := by
  let m := p+2
  let n := d*m
  have L : m≤n := by simpa [n] using Nat.mul_le_mul_right m (show 1≤d by omega)
  have H : 2≤n := by dsimp [m] at L; omega
  let b : Fin (n+1) := ⟨1,by omega⟩
  let c := Fin.last n
  have ab : (0 : Fin (n+1))≠b := by intro e; have h:=congrArg Fin.val e; simp [b] at h
  have bc : b≠c := by intro e; have h:=congrArg Fin.val e; simp [b,c] at h; omega
  have ac : (0 : Fin (n+1))≠c := by intro e; have h:=congrArg Fin.val e; simp [c] at h; omega
  refine ⟨n,0,b,c,paint m,path_acyclic _,ab,bc,ac,valid m,?_⟩
  rw [mass]
  have low := Nat.mul_le_mul_left q (path_distance_sum_lower_any n b)
  have cmp := Nat.mul_le_mul_right m (show p+1≤2*d*q by omega)
  have K : p*(m+1)<q*(2*n) := by
    have L : p*(m+1)=p*m+p := by ring
    have R : q*(2*n)=(2*d*q)*m := by unfold n; ring
    rw [L,R]
    rw [Nat.add_mul,one_mul] at cmp
    dsimp [m] at ⊢ cmp
    omega
  exact K.trans_le low

theorem sharp_all_colors {k p q : ℕ} (hk : 0<k)
    (h : factorDen k*p<factorNum k*q) : SmallerFails k p q := by
  by_cases k1 : k=1
  · subst k
    simp [factorNum,factorDen] at h
    exact from_periodic (d:=3) (by decide) h (fun _ x=>paintOne x.val) validOne massOne
  by_cases k2 : k=2
  · subst k
    simp [factorNum,factorDen] at h
    exact from_periodic (d:=2) (by decide) h (fun _ x=>paintTwo x.val) validTwo massTwo
  by_cases k3 : k=3
  · subst k
    simp [factorNum,factorDen] at h
    obtain ⟨m,a,b,c,f,prop⟩ := no_smaller_constant p q h
    exact ⟨4*m,a,b,c,f,prop⟩
  simp [factorNum,factorDen,k1,k2,k3] at h
  let paint (m : ℕ) (_ : Fin (1*m+1)) : Finset (Fin k) := {⟨0,hk⟩}
  have valid (m : ℕ) : DegreeTwoRainbow.Rainbow (pathGraph (1*m+1)) (paint m) := by
    intro x h
    simp [paint] at h
  have mass (m : ℕ) : (∑ i,(paint m i).card)=m+1 := by simp [paint]
  exact from_periodic (d:=1) (by decide) (by simpa using h) paint valid mass

#print axioms sharp_all_colors
end TreeTriameter.SetLabels
