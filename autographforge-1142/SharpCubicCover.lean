import CubicResidue
import MatchingTotal
import CubicResidue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sharp examples for the connected cubic triangle-free edge-cover bound.
Contracting the private odd twigs leaves a chain of three-edge stars. -/
namespace SharpCubicCover
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
open Finset SimpleGraph
open scoped Sym2
abbrev Core (k : ℕ) := Fin (k+1) ⊕ (Fin k ⊕ Fin k)
abbrev Twig (k : ℕ) := Bool ⊕ (Fin k ⊕ (Fin k × Bool))
abbrev V (k : ℕ) := Core k ⊕ (Fin 9 ⊕ (Twig k × Fin 7))

instance instCoreEq (k : ℕ) : DecidableEq (Core k) :=
  inferInstanceAs (DecidableEq (Fin (k+1) ⊕ (Fin k ⊕ Fin k)))
instance instTwigEq (k : ℕ) : DecidableEq (Twig k) :=
  inferInstanceAs (DecidableEq (Bool ⊕ (Fin k ⊕ (Fin k × Bool))))
instance instVEq (k : ℕ) : DecidableEq (V k) :=
  inferInstanceAs (DecidableEq (Core k ⊕ (Fin 9 ⊕ (Twig k × Fin 7))))

def pathSupport {k : ℕ} (a : Fin (k+1)) : Core k := .inl a
def extraSupport {k : ℕ} (i : Fin k) : Core k := .inr (.inl i)
def center {k : ℕ} (i : Fin k) : Core k := .inr (.inr i)
def endTwig {k : ℕ} (b : Bool) : Twig k := .inl b
def middleTwig {k : ℕ} (i : Fin k) : Twig k := .inr (.inl i)
def extraTwig {k : ℕ} (i : Fin k) (b : Bool) : Twig k := .inr (.inr (i,b))

def coreV {k : ℕ} (c : Core k) : V k := .inl c
def largeV {k : ℕ} (a : Fin 9) : V k := .inr (.inl a)
def twigV {k : ℕ} (i : Twig k) (a : Fin 7) : V k := .inr (.inr (i,a))

def supportOf {k : ℕ} : Twig k → Core k
  | .inl false => pathSupport 0
  | .inl true => pathSupport (Fin.last k)
  | .inr (.inl i) => pathSupport i.succ
  | .inr (.inr (i,_)) => extraSupport i

def coreAdj {k : ℕ} : Core k → Core k → Prop
  | .inl i,.inr (.inr c) => i=c.castSucc ∨ i=c.succ
  | .inr (.inr c),.inl i => i=c.castSucc ∨ i=c.succ
  | .inr (.inl i),.inr (.inr c) => i=c
  | .inr (.inr c),.inr (.inl i) => i=c
  | _,_ => False

def mask7 : Fin 7 → ℕ := ![112,56,56,70,7,7,9]
def par7 : Fin 7 → Fin 7 := ![6,3,3,6,0,0,6]
def lev7 : Fin 7 → ℕ := ![1,2,2,1,2,2,0]

def A7 (i j : Fin 7) : Prop := (mask7 i).testBit j.val=true
instance (i j : Fin 7) : Decidable (A7 i j) :=
  inferInstanceAs (Decidable ((mask7 i).testBit j.val=true))
private theorem A7_symm : ∀ i j,A7 i j → A7 j i := by decide
private theorem A7_loop : ∀ i,¬A7 i i := by decide
private theorem A7_tf : ∀ i j l,A7 i j → A7 i l → ¬A7 j l := by decide

def mask9 : Fin 9 → ℕ := ![276,296,73,134,97,146,148,104,3]
def par9 : Fin 9 → Fin 9 := ![8,8,0,1,0,1,2,3,8]
def lev9 : Fin 9 → ℕ := ![1,1,2,2,2,2,3,3,0]

def A9 (i j : Fin 9) : Prop := (mask9 i).testBit j.val=true
instance (i j : Fin 9) : Decidable (A9 i j) :=
  inferInstanceAs (Decidable ((mask9 i).testBit j.val=true))
private theorem A9_symm : ∀ i j,A9 i j → A9 j i := by decide
private theorem A9_loop : ∀ i,¬A9 i i := by decide
private theorem A9_tf : ∀ i j l,A9 i j → A9 i l → ¬A9 j l := by decide

def Adj {k : ℕ} : V k → V k → Prop
  | .inl x,.inl y => coreAdj x y
  | .inl x,.inr (.inl a) => x=pathSupport 0 ∧ a=8
  | .inr (.inl a),.inl x => x=pathSupport 0 ∧ a=8
  | .inl x,.inr (.inr (j,a)) => x=supportOf j ∧ a=6
  | .inr (.inr (j,a)),.inl x => x=supportOf j ∧ a=6
  | .inr (.inl a),.inr (.inl b) => A9 a b
  | .inr (.inr (j,a)),.inr (.inr (i,b)) => j=i ∧ A7 a b
  | _,_ => False

instance decCore {k : ℕ} (u v : Core k) : Decidable (coreAdj u v) := by
  rcases u with a|(a|a) <;> rcases v with b|(b|b) <;>
    unfold coreAdj <;> infer_instance
instance decAdj {k : ℕ} (u v : V k) : Decidable (Adj u v) := by
  rcases u with a|(a|⟨j,a⟩) <;> rcases v with b|(b|⟨i,b⟩) <;> unfold Adj <;> infer_instance

private theorem core_symm {k : ℕ} {u v : Core k} (h : coreAdj u v) : coreAdj v u := by
  rcases u with a|(a|a) <;> rcases v with b|(b|b) <;> exact h

private theorem core_loop {k : ℕ} (u : Core k) : ¬coreAdj u u := by
  rcases u with a|(a|a) <;> exact id

def G (k : ℕ) : SimpleGraph (V k) where
  Adj := Adj
  symm := ⟨by
    rintro (a|(a|⟨j,a⟩)) (b|(b|⟨i,b⟩)) h
    · exact core_symm h
    · exact h
    · exact h
    · exact h
    · exact A9_symm _ _ h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,A7_symm _ _ h.2⟩⟩
  loopless := ⟨by
    rintro (a|(a|⟨j,a⟩)) h
    · exact core_loop _ h
    · exact A9_loop _ h
    · exact A7_loop _ h.2⟩

instance (k : ℕ) : DecidableRel (G k).Adj := fun _ _=>inferInstanceAs (Decidable (Adj _ _))

theorem order_exact (k : ℕ) : Fintype.card (V k)=24*(k+1) := by
  simp [Fintype.card_sum,Fintype.card_prod]
  omega


private def H7 : SimpleGraph (Fin 7) where
  Adj := A7
  symm := ⟨A7_symm⟩
  loopless := ⟨A7_loop⟩
private instance : DecidableRel H7.Adj := inferInstanceAs (DecidableRel A7)
private def H9 : SimpleGraph (Fin 9) where
  Adj := A9
  symm := ⟨A9_symm⟩
  loopless := ⟨A9_loop⟩
private instance : DecidableRel H9.Adj := inferInstanceAs (DecidableRel A9)

private theorem localdegree7 : ∀ a : Fin 7,H7.degree a=(if a=6 then 2 else 3) := by decide
private theorem localdegree9 : ∀ a : Fin 9,H9.degree a=(if a=8 then 2 else 3) := by decide

private theorem twig_degree {k : ℕ} (j : Twig k) (v : Fin 7) :
    (G k).degree (twigV j v)=3 := by
  let L : Finset (V k) := (H7.neighborFinset v).image (twigV j)
  let R : Finset (V k) := if v=6 then {coreV (supportOf j)} else ∅
  have P : (G k).neighborFinset (twigV j v)=L∪R := by
    ext x
    rw [(G k).mem_neighborFinset]
    have K (a : Fin 7) : a∈H7.neighborFinset v ↔ A7 v a := H7.mem_neighborFinset v a
    rcases x with a|(a|⟨i,a⟩)
    · by_cases h : v=6 <;> simp [G,Adj,coreV,twigV,L,R,h,eq_comm]
    · by_cases h : v=6 <;> simp [G,Adj,coreV,twigV,L,R,h]
    · by_cases h : v=6 <;> simp [G,Adj,coreV,twigV,L,R,h,K,eq_comm,and_comm]
  have dis : Disjoint L R := by
    by_cases h : v=6
    · rw [Finset.disjoint_left]
      simp only [R,h,if_true,mem_singleton,L,mem_image]
      rintro x ⟨a,ha,eq⟩ rfl
      simp [twigV,coreV] at eq
    · simp [R,h]
  have C : L.card=H7.degree v := by
    have I : Function.Injective (twigV j) := fun _ _ e=>congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj e))
    rw [card_image_of_injective _ I,card_neighborFinset_eq_degree]
  rw [← card_neighborFinset_eq_degree,P,card_union_of_disjoint dis,C,localdegree7]
  by_cases h : v=6 <;> simp [R,h]

private theorem large_degree {k : ℕ} (v : Fin 9) :
    (G k).degree (largeV v)=3 := by
  let L : Finset (V k) := (H9.neighborFinset v).image largeV
  let R : Finset (V k) := if v=8 then {coreV (pathSupport 0)} else ∅
  have P : (G k).neighborFinset (largeV v)=L∪R := by
    ext x
    rw [(G k).mem_neighborFinset]
    have K (a : Fin 9) : a∈H9.neighborFinset v ↔ A9 v a := H9.mem_neighborFinset v a
    rcases x with a|(a|⟨i,a⟩)
    · by_cases h : v=8 <;> simp [G,Adj,coreV,largeV,L,R,h,eq_comm]
    · by_cases h : v=8 <;> simp [G,Adj,coreV,largeV,L,R,h,K]
    · by_cases h : v=8 <;> simp [G,Adj,coreV,largeV,L,R,h]
  have dis : Disjoint L R := by
    by_cases h : v=8
    · rw [Finset.disjoint_left]
      simp only [R,h,if_true,mem_singleton,L,mem_image]
      rintro x ⟨a,ha,eq⟩ rfl
      simp [largeV,coreV] at eq
    · simp [R,h]
  have C : L.card=H9.degree v := by
    have I : Function.Injective (@largeV k) := fun _ _ e=>Sum.inl.inj (Sum.inr.inj e)
    rw [card_image_of_injective _ I,card_neighborFinset_eq_degree]
  rw [← card_neighborFinset_eq_degree,P,card_union_of_disjoint dis,C,localdegree9]
  by_cases h : v=8 <;> simp [R,h]

private theorem center_degree {k : ℕ} (i : Fin k) :
    (G k).degree (coreV (center i))=3 := by
  let a := coreV (pathSupport i.castSucc)
  let b := coreV (pathSupport i.succ)
  let c := coreV (extraSupport i)
  have hc : (G k).neighborFinset (coreV (center i))={a,b,c} := by
    ext x
    rw [(G k).mem_neighborFinset]
    rcases x with (j|(j|j))|(l|⟨j,l⟩)
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,pathSupport,extraSupport]
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,pathSupport,extraSupport]
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,pathSupport,extraSupport]
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,pathSupport,extraSupport]
    · rcases j with bt|(j|⟨j,bt⟩)
      · cases bt <;> simp [a,b,c,G,Adj,coreV,center,pathSupport,extraSupport,supportOf]
      · simp [a,b,c,G,Adj,coreV,center,pathSupport,extraSupport,supportOf,middleTwig]
      · simp [a,b,c,G,Adj,coreV,center,pathSupport,extraSupport,supportOf]
  have bc : b≠c := by simp [b,c,coreV,pathSupport,extraSupport]
  have ab : a≠b := by simp [a,b,coreV,pathSupport,Fin.ext_iff]
  have ac : a≠c := by simp [a,c,coreV,pathSupport,extraSupport]
  rw [← card_neighborFinset_eq_degree,hc,
    card_insert_of_notMem (by simp [ab,ac]),card_pair bc]

private theorem extra_degree {k : ℕ} (i : Fin k) :
    (G k).degree (coreV (extraSupport i))=3 := by
  let a := coreV (center i)
  let b := twigV (extraTwig i false) 6
  let c := twigV (extraTwig i true) 6
  have hc : (G k).neighborFinset (coreV (extraSupport i))={a,b,c} := by
    ext x
    rw [(G k).mem_neighborFinset]
    rcases x with (j|(j|j))|(l|⟨j,l⟩)
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,twigV,extraTwig,extraSupport]
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,twigV,extraTwig,extraSupport]
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,twigV,extraTwig,extraSupport,eq_comm]
    · simp [a,b,c,G,Adj,coreV,coreAdj,center,twigV,extraTwig,extraSupport,pathSupport]
    · rcases j with b₀|(j|⟨j,b₀⟩)
      · cases b₀ <;> simp [a,b,c,G,Adj,coreV,center,pathSupport,twigV,extraTwig,extraSupport,supportOf]
      · simp [a,b,c,G,Adj,coreV,center,pathSupport,twigV,extraTwig,extraSupport,supportOf,middleTwig]
      · cases b₀ <;> simp [a,b,c,G,Adj,coreV,center,pathSupport,twigV,extraTwig,extraSupport,supportOf,eq_comm]
  have bc : b≠c := by simp [b,c,twigV,extraTwig]
  have ab : a≠b := by simp [a,b,coreV,twigV]
  have ac : a≠c := by simp [a,c,coreV,twigV]
  rw [← card_neighborFinset_eq_degree,hc,
    card_insert_of_notMem (by simp [ab,ac]),card_pair bc]

private def pLeft {k : ℕ} (i : Fin (k+1)) : V k :=
  if h : i.val=0 then twigV (endTwig false) 6
  else coreV (center ⟨i.val-1,by omega⟩)

private def pRight {k : ℕ} (i : Fin (k+1)) : V k :=
  if h : i.val=k then twigV (endTwig true) 6
  else coreV (center ⟨i.val,by omega⟩)

private def bud {k : ℕ} (i : Fin (k+1)) : V k :=
  if h : i.val=0 then largeV 8 else twigV (middleTwig ⟨i.val-1,by omega⟩) 6

private theorem path_degree {k : ℕ} (i : Fin (k+1)) :
    (G k).degree (coreV (pathSupport i))=3 := by
  have hc : (G k).neighborFinset (coreV (pathSupport i))={pLeft i,pRight i,bud i} := by
    ext x
    rw [(G k).mem_neighborFinset]
    rcases x with (j|(j|j))|(l|⟨q,l⟩)
    · by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [G,Adj,coreV,coreAdj,pathSupport,center,twigV,largeV]
    · by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [G,Adj,coreV,coreAdj,pathSupport,extraSupport,center,twigV,largeV]
    · have hJ := j.isLt
      by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [G,Adj,coreV,coreAdj,pathSupport,center,twigV,largeV,
          Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] <;> omega
    · by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [G,Adj,coreV,coreAdj,pathSupport,center,twigV,largeV,Fin.ext_iff,h0]
    · rcases q with bt|(q|⟨q,bt⟩)
      all_goals try cases bt
      all_goals by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [G,Adj,coreV,coreAdj,pathSupport,center,twigV,largeV,Fin.ext_iff,
          endTwig,middleTwig,supportOf,extraTwig,extraSupport,h0,hk] <;> omega
  have left_ne_right : pLeft i≠pRight i := by
    by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
      (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
      (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
      simp [twigV,endTwig,coreV,center,Fin.ext_iff]; omega
  have left_ne_bud : pLeft i≠bud i := by
    by_cases h0 : i.val=0 <;>
      simp [pLeft,bud,h0,twigV,endTwig,middleTwig,largeV,coreV,center]
  have right_ne_bud : pRight i≠bud i := by
    by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
      (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
      (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
      simp [twigV,endTwig,middleTwig,largeV,coreV,center]
  rw [← card_neighborFinset_eq_degree,hc,
    card_insert_of_notMem (by simp [left_ne_right,left_ne_bud]),card_pair right_ne_bud]

theorem cubic (k : ℕ) (u : V k) : (G k).degree u=3 := by
  rcases u with (i|(i|i))|(v|⟨j,v⟩)
  · exact path_degree i
  · exact extra_degree i
  · exact center_degree i
  · exact large_degree v
  · exact twig_degree j v


private theorem core_tf {k : ℕ} (a b c : Core k) :
    coreAdj a b → coreAdj a c → ¬coreAdj b c := by
  rcases a with x|(x|x) <;> rcases b with y|(y|y) <;> rcases c with z|(z|z) <;>
    simp [coreAdj]

theorem trianglefree (k : ℕ) (u v w : V k) :
    (G k).Adj u v → (G k).Adj u w → ¬(G k).Adj v w := by
  rcases u with a|(a|⟨i,a⟩) <;> rcases v with b|(b|⟨j,b⟩) <;> rcases w with c|(c|⟨l,c⟩) <;>
    simp only [G,Adj] <;> try tauto
  all_goals grind [core_tf,core_loop,A7_tf,A7_loop,A9_tf,A9_loop,A7_symm,A9_symm]

private theorem par7_ok : ∀ a : Fin 7,a≠6 → A7 (par7 a) a ∧ lev7 (par7 a)<lev7 a := by decide
private theorem par9_ok : ∀ a : Fin 9,a≠8 → A9 (par9 a) a ∧ lev9 (par9 a)<lev9 a := by decide

private theorem reach_small {k : ℕ} (j : Twig k) (v : Fin 7) :
    (G k).Reachable (twigV j 6) (twigV j v) := by
  induction n : lev7 v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=6
    · subst v; exact .rfl
    · obtain ⟨e,lt⟩ := par7_ok v h
      exact (ih (lev7 (par7 v)) (n ▸ lt) _ rfl).trans
        ((show (G k).Adj (twigV j (par7 v)) (twigV j v) from ⟨rfl,e⟩).reachable)

private theorem reach_large {k : ℕ} (v : Fin 9) :
    (G k).Reachable (largeV 8) (largeV v) := by
  induction n : lev9 v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=8
    · subst v; exact .rfl
    · obtain ⟨e,lt⟩ := par9_ok v h
      exact (ih (lev9 (par9 v)) (n ▸ lt) _ rfl).trans
        ((show (G k).Adj (largeV (par9 v)) (largeV v) from e).reachable)

private theorem reach_ps {k : ℕ} (i : Fin (k+1)) :
    (G k).Reachable (coreV (pathSupport 0)) (coreV (pathSupport i)) := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => exact .rfl
  | succ j ih =>
    let q : Fin k := ⟨j,by omega⟩
    have H₀ : (G k).Adj (coreV (pathSupport q.castSucc)) (coreV (center q)) := Or.inl rfl
    have H₁ : (G k).Adj (coreV (center q)) (coreV (pathSupport q.succ)) := Or.inr rfl
    exact ((ih (by omega)).trans H₀.reachable).trans H₁.reachable

private theorem reach_center {k : ℕ} (i : Fin k) :
    (G k).Reachable (coreV (pathSupport 0)) (coreV (center i)) :=
  (reach_ps i.castSucc).trans ((show (G k).Adj (coreV (pathSupport i.castSucc)) (coreV (center i))
    from Or.inl rfl).reachable)

private theorem reach_core {k : ℕ} (u : Core k) :
    (G k).Reachable (coreV (pathSupport 0)) (coreV u) := by
  rcases u with j|(j|j)
  · exact reach_ps j
  · exact (reach_center j).trans ((show (G k).Adj (coreV (center j))
      (coreV (extraSupport j)) from rfl).reachable)
  · exact reach_center j

theorem connected (k : ℕ) : (G k).Connected := by
  have H (v : V k) : (G k).Reachable (coreV (pathSupport 0)) v := by
    rcases v with a|(a|⟨j,a⟩)
    · exact reach_core a
    · exact ((show (G k).Adj (coreV (pathSupport 0)) (largeV 8) from ⟨rfl,rfl⟩).reachable).trans
        (reach_large a)
    · exact ((reach_core (supportOf j)).trans ((show (G k).Adj (coreV (supportOf j)) (twigV j 6)
        from ⟨rfl,rfl⟩).reachable)).trans (reach_small j a)
  exact SimpleGraph.Connected.mk fun u v=>(H u).symm.trans (H v)


abbrev Tag (k : ℕ) := Fin k ⊕ (Unit ⊕ Twig k)
def mark {k : ℕ} : V k → Option (Tag k)
  | .inl (.inr (.inr i)) => some (.inl i)
  | .inr (.inl _) => some (.inr (.inl ()))
  | .inr (.inr (j,_)) => some (.inr (.inr j))
  | _ => none

private theorem support_not_center {k : ℕ} (j : Twig k) (i : Fin k) :
    supportOf j ≠ center i := by
  rcases j with b|(r|⟨r,b⟩)
  · cases b <;> simp [supportOf,center,pathSupport]
  · simp [supportOf,center,pathSupport,middleTwig]
  · simp [supportOf,center,extraSupport]

private theorem mark_adj {k : ℕ} {u v : V k} (e : (G k).Adj u v)
    {a b : Tag k} (ha : mark u=some a) (hb : mark v=some b) : a=b := by
  rcases u with (i|(i|i))|(c|⟨j,c⟩) <;> rcases v with (i'|(i'|i'))|(c'|⟨j',c'⟩) <;>
    simp [G,Adj,mark,coreAdj,pathSupport] at ha hb e
  all_goals first
    | exact False.elim (support_not_center j' i e.1.symm)
    | exact False.elim (support_not_center j i' e.1.symm)
    | rw [←ha,←hb,e.1]
    | rw [←ha,←hb]

def Cluster {k : ℕ} (a : Tag k) : Finset (V k) :=
  univ.filter (fun v=>mark v=some a)

private theorem c_center {k : ℕ} (i : Fin k) : (Cluster (Sum.inl i : Tag k)).card=1 := by
  have E : Cluster (Sum.inl i : Tag k)={coreV (center i)} := by
    ext x
    simp only [Cluster,mem_filter,mem_univ,true_and]
    rcases x with (a|(a|a))|(a|⟨j,a⟩) <;> simp [Cluster,mark,coreV,center]
  rw [E,card_singleton]

private theorem c_large (k : ℕ) : (Cluster (Sum.inr (.inl ()) : Tag k)).card=9 := by
  have E : Cluster (Sum.inr (.inl ()) : Tag k)=(univ : Finset (Fin 9)).image largeV := by
    ext x
    simp only [Cluster,mem_filter,mem_univ,true_and]
    rcases x with (a|(a|a))|(a|⟨j,a⟩) <;> simp [Cluster,mark,largeV]
  have h : Function.Injective (@largeV k) := fun _ _ e=>Sum.inl.inj (Sum.inr.inj e)
  rw [E,card_image_of_injective _ h,card_univ,Fintype.card_fin]

private theorem c_twig {k : ℕ} (j : Twig k) : (Cluster (Sum.inr (.inr j) : Tag k)).card=7 := by
  have E : Cluster (Sum.inr (.inr j) : Tag k)=(univ : Finset (Fin 7)).image (twigV j) := by
    ext x
    simp only [Cluster,mem_filter,mem_univ,true_and]
    rcases x with (a|(a|a))|(a|⟨i,a⟩) <;> simp [Cluster,mark,twigV,eq_comm]
  have h : Function.Injective (twigV j) := fun _ _ e=>congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj e))
  rw [E,card_image_of_injective _ h,card_univ,Fintype.card_fin]

private theorem edge_iff {k : ℕ} (e : Finset (V k)) :
    e∈MatchingTotal.edges (G k) ↔ ∃ x y,(G k).Adj x y ∧ e={x,y} := by
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,(G k).mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,e,rfl⟩
    exact mem_image.mpr ⟨s(x,y),(G k).mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

def EdgeCover {k : ℕ} (S : Finset (Finset (V k))) : Prop :=
  S⊆MatchingTotal.edges (G k) ∧ ∀ v,∃ e∈S,v∈e

def bucket {k : ℕ} (S : Finset (Finset (V k))) (c : Tag k) :
    Finset (Finset (V k)) := S.filter (fun e => ∃ x∈e,mark x=some c)

private theorem bucket_sub {k : ℕ} (S : Finset (Finset (V k))) (c : Tag k) :
    bucket S c⊆S := filter_subset _ _

private theorem bucket_dis {k : ℕ} {S : Finset (Finset (V k))}
    (h : EdgeCover S) {c d : Tag k} (ne : c≠d) :
    Disjoint (bucket S c) (bucket S d) := by
  rw [Finset.disjoint_left]
  intro e ec ed
  obtain ⟨eS,x,hx,hxc⟩ := mem_filter.mp ec
  obtain ⟨_,y,hy,hyd⟩ := mem_filter.mp ed
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff _).mp (h.1 eS)
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ne (Option.some.inj (hxc.symm.trans hyd))
  · exact ne (mark_adj ab hxc hyd)
  · exact ne (mark_adj ab.symm hxc hyd)
  · exact ne (Option.some.inj (hxc.symm.trans hyd))

private theorem bucket_size {k : ℕ} {S : Finset (Finset (V k))}
    (h : EdgeCover S) (c : Tag k) : (Cluster c).card ≤ 2*(bucket S c).card := by
  have sub : Cluster c⊆(bucket S c).biUnion id := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := h.2 x
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,x,hxe,(mem_filter.mp hx).2⟩,hxe⟩
  have H := card_biUnion_le_card_mul (bucket S c) id 2 (fun e he=>by
    obtain ⟨a,b,ab,rfl⟩ := (edge_iff e).mp (h.1 (bucket_sub S c he))
    exact (card_pair ab.ne).le)
  exact (card_le_card sub).trans (by simpa [Nat.mul_comm] using H)

def charge {k : ℕ} : Tag k→ℕ
  | .inl _ => 1
  | .inr (.inl _) => 5
  | .inr (.inr _) => 4

private theorem charge_sum (k : ℕ) : (∑ c : Tag k, charge c)=13*(k+1) := by
  simp [Fintype.sum_sum_type,charge,Fintype.card_sum,Fintype.card_prod]
  omega

theorem cover_lower {k : ℕ} {S : Finset (Finset (V k))} (h : EdgeCover S) :
    13*(k+1) ≤ S.card := by
  classical
  have each (c : Tag k) : charge c≤(bucket S c).card := by
    have H := bucket_size h c
    rcases c with i|(u|j)
    · rw [c_center] at H
      change 1≤_
      omega
    · cases u
      rw [c_large] at H
      change 5≤_
      omega
    · rw [c_twig] at H
      change 4≤_
      omega
  have card : ((univ : Finset (Tag k)).biUnion (bucket S)).card =
      ∑ c : Tag k,(bucket S c).card := by
    apply card_biUnion
    intro x hx y hy ne
    exact bucket_dis h ne
  have K : ((univ : Finset (Tag k)).biUnion (bucket S)) ⊆ S := by
    intro e he
    obtain ⟨c,_,hb⟩ := mem_biUnion.mp he
    exact bucket_sub S c hb
  calc
    _ = ∑ c : Tag k,charge c := (charge_sum k).symm
    _ ≤ ∑ c : Tag k,(bucket S c).card := sum_le_sum fun c _=>each c
    _ = _ := card.symm
    _ ≤ _ := card_le_card K

private def pairs7 : Finset (Fin 7 × Fin 7) := {(0,4),(1,3),(2,5)}
private def pairs9 : Finset (Fin 9 × Fin 9) := {(0,2),(1,3),(4,5),(6,7)}

private theorem P7adj : ∀ a : Fin 7 × Fin 7, a∈pairs7 → A7 a.1 a.2 := by decide
private theorem P9adj : ∀ a : Fin 9 × Fin 9, a∈pairs9 → A9 a.1 a.2 := by decide
private theorem P7cover : ∀ v : Fin 7, v≠6 → ∃ a∈pairs7,v=a.1 ∨ v=a.2 := by decide
private theorem P9cover : ∀ v : Fin 9, v≠8 → ∃ a∈pairs9,v=a.1 ∨ v=a.2 := by decide
private theorem P7card : pairs7.card=3 := by decide
private theorem P9card : pairs9.card=4 := by decide

private def twigCover {k : ℕ} (j : Twig k) : Finset (Finset (V k)) :=
  insert {twigV j 6,coreV (supportOf j)}
    (pairs7.image fun a=> {twigV j a.1,twigV j a.2})

private def largeCover (k : ℕ) : Finset (Finset (V k)) :=
  insert {largeV 8,coreV (pathSupport 0)}
    (pairs9.image fun a=> {largeV a.1,largeV a.2})

private def centerCover (k : ℕ) : Finset (Finset (V k)) :=
  univ.image fun i : Fin k=> {coreV (center i),coreV (pathSupport i.castSucc)}

private def allCover (k : ℕ) : Finset (Finset (V k)) :=
  ((univ : Finset (Twig k)).biUnion twigCover ∪ largeCover k) ∪ centerCover k

private theorem twig_cover_mem {k : ℕ} {S : Finset (V k)} (j : Twig k)
    (h : S∈twigCover j) : S∈MatchingTotal.edges (G k) := by
  apply (edge_iff _).mpr
  rcases mem_insert.mp h with rfl|e
  · exact ⟨twigV j 6,coreV (supportOf j),⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp e
    exact ⟨twigV j a.1,twigV j a.2,⟨rfl,P7adj a ha⟩,rfl⟩

private theorem large_cover_mem {k : ℕ} {S : Finset (V k)}
    (h : S∈largeCover k) : S∈MatchingTotal.edges (G k) := by
  apply (edge_iff _).mpr
  rcases mem_insert.mp h with rfl|e
  · exact ⟨largeV 8,coreV (pathSupport 0),⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp e
    exact ⟨largeV a.1,largeV a.2,P9adj a ha,rfl⟩

private theorem all_valid (k : ℕ) : allCover k ⊆ MatchingTotal.edges (G k) := by
  intro S h
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact twig_cover_mem j hj
    · exact large_cover_mem h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (edge_iff _).mpr ⟨coreV (center i),coreV (pathSupport i.castSucc),Or.inl rfl,rfl⟩

private theorem twig_witness {k : ℕ} (j : Twig k) :
    {twigV j 6,coreV (supportOf j)}∈allCover k :=
  mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨j,mem_univ _,mem_insert_self _ _⟩))

private theorem large_witness (k : ℕ) :
    {largeV 8,coreV (pathSupport 0)}∈allCover k :=
  mem_union_left _ (mem_union_right _ (mem_insert_self _ _))

private theorem all_vertices (k : ℕ) (v : V k) : ∃ S∈allCover k,v∈S := by
  rcases v with (i|(i|i))|(v|⟨j,v⟩)
  · by_cases hi : i.val=0
    · have eq : i=0 := Fin.ext hi
      subst i
      exact ⟨_,large_witness k,mem_insert_of_mem (mem_singleton_self _)⟩
    · let j : Fin k := ⟨i.val-1,by omega⟩
      have eq : j.succ=i := Fin.ext (by change i.val-1+1=i.val; omega)
      exact ⟨_,twig_witness (middleTwig j),mem_insert_of_mem
        (mem_singleton.mpr (by change coreV (pathSupport i)=coreV (pathSupport j.succ); rw [eq]))⟩
  · exact ⟨_,twig_witness (extraTwig i false),mem_insert_of_mem (mem_singleton_self _)⟩
  · exact ⟨_,mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩),mem_insert_self _ _⟩
  · by_cases hv : v=8
    · subst v
      exact ⟨_,large_witness k,mem_insert_self _ _⟩
    · obtain ⟨a,ha,hm⟩ := P9cover v hv
      refine ⟨{largeV a.1,largeV a.2},mem_union_left _ (mem_union_right _
        (mem_insert_of_mem (mem_image.mpr ⟨a,ha,rfl⟩))),?_⟩
      rcases hm with e|e
      · rw [e]; exact mem_insert_self _ _
      · rw [e]; exact mem_insert_of_mem (mem_singleton_self _)
  · by_cases hv : v=6
    · subst v
      exact ⟨_,twig_witness j,mem_insert_self _ _⟩
    · obtain ⟨a,ha,hm⟩ := P7cover v hv
      refine ⟨{twigV j a.1,twigV j a.2},mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨j,mem_univ _,mem_insert_of_mem (mem_image.mpr ⟨a,ha,rfl⟩)⟩)),?_⟩
      rcases hm with e|e
      · rw [e]; exact mem_insert_self _ _
      · rw [e]; exact mem_insert_of_mem (mem_singleton_self _)

private theorem all_card_le (k : ℕ) : (allCover k).card≤13*(k+1) := by
  have t (j : Twig k) : (twigCover j).card≤4 := by
    have q : (pairs7.image fun a=> ({twigV j a.1,twigV j a.2} : Finset (V k))).card ≤ pairs7.card :=
      card_image_le
    rw [P7card] at q
    exact (card_insert_le _ _).trans (Nat.succ_le_succ q)
  have l : (largeCover k).card≤5 := by
    have q : (pairs9.image fun a=> ({largeV a.1,largeV a.2} : Finset (V k))).card ≤ pairs9.card :=
      card_image_le
    rw [P9card] at q
    exact (card_insert_le _ _).trans (Nat.succ_le_succ q)
  have c : (centerCover k).card≤k := by
    apply card_image_le.trans
    simp
  have all := card_biUnion_le_card_mul (univ : Finset (Twig k)) twigCover 4 (fun j _=>t j)
  simp [Fintype.card_sum,Fintype.card_prod] at all
  have add := card_union_le ((univ : Finset (Twig k)).biUnion twigCover) (largeCover k)
  have add2 := card_union_le ((univ : Finset (Twig k)).biUnion twigCover ∪ largeCover k) (centerCover k)
  unfold allCover
  omega

theorem cover_exact (k : ℕ) : (∃ (S : Finset (Finset (V k))),EdgeCover S ∧ S.card=13*(k+1)) ∧
    ∀ S,EdgeCover (k:=k) S → 13*(k+1)≤S.card := by
  have h : EdgeCover (allCover k) := ⟨all_valid k,all_vertices k⟩
  exact ⟨⟨allCover k,h,Nat.le_antisymm (all_card_le k) (cover_lower h)⟩,fun _ e=>cover_lower e⟩

theorem residue_exact (k r : ℕ) (h : CubicResidue.Replay
    ((univ : Finset (V k)).val.map (fun v=>(G k).degree v)) r) : r=6*(k+1) := by
  apply CubicResidue.replay_unique h
  exact CubicResidue.degrees_of_cubic (G k) (cubic k) (6*(k+1)) (by rw [order_exact]; omega)

theorem exact_family (k : ℕ) : Fintype.card (V k)=24*(k+1) ∧ (G k).Connected ∧
    (∀ v,(G k).degree v=3) ∧
    (∀ u v w,(G k).Adj u v → (G k).Adj v w → ¬(G k).Adj w u) ∧
    (∃ (S : Finset (Finset (V k))),EdgeCover S ∧ S.card=13*(k+1)) ∧
    (∀ S,EdgeCover (k:=k) S → 13*(k+1)≤S.card) ∧
    CubicResidue.Replay ((univ : Finset (V k)).val.map (fun v=>(G k).degree v)) (6*(k+1)) := by
  refine ⟨order_exact k,connected k,cubic k,(fun u v w a b c=>trianglefree k u v w a c.symm b),(cover_exact k).1,(cover_exact k).2,?_⟩
  exact CubicResidue.degrees_of_cubic (G k) (cubic k) (6*(k+1)) (by rw [order_exact]; omega)

#print axioms SharpCubicCover.cover_exact
#print axioms SharpCubicCover.residue_exact
#print axioms SharpCubicCover.exact_family
end SharpCubicCover
