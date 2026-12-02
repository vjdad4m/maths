import AttachmentKit
import MatchingTotal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace CubicAttachment
namespace Graft
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
open Finset SimpleGraph
open scoped Sym2
abbrev Core (k : ℕ) := Fin (k+1) ⊕ (Fin k ⊕ Fin k)
abbrev Twig (k : ℕ) := Bool ⊕ (Fin k ⊕ (Fin k × Bool))
abbrev VT (bS bL : Kit) (k : ℕ) := Core k ⊕ (Fin bL.size ⊕ (Twig k × Fin bS.size))

instance instCoreEq (k : ℕ) : DecidableEq (Core k) :=
  inferInstanceAs (DecidableEq (Fin (k+1) ⊕ (Fin k ⊕ Fin k)))
instance instTwigEq (k : ℕ) : DecidableEq (Twig k) :=
  inferInstanceAs (DecidableEq (Bool ⊕ (Fin k ⊕ (Fin k × Bool))))
instance instVEq (bS bL : Kit) (k : ℕ) : DecidableEq (VT bS bL k) :=
  inferInstanceAs (DecidableEq (Core k ⊕ (Fin bL.size ⊕ (Twig k × Fin bS.size))))

def pathSupport {k : ℕ} (a : Fin (k+1)) : Core k := .inl a
def extraSupport {k : ℕ} (i : Fin k) : Core k := .inr (.inl i)
def center {k : ℕ} (i : Fin k) : Core k := .inr (.inr i)
def endTwig {k : ℕ} (b : Bool) : Twig k := .inl b
def middleTwig {k : ℕ} (i : Fin k) : Twig k := .inr (.inl i)
def extraTwig {k : ℕ} (i : Fin k) (b : Bool) : Twig k := .inr (.inr (i,b))

def coreV (bS bL : Kit) {k : ℕ} (c : Core k) : VT bS bL k := .inl c
def largeV (bS bL : Kit) {k : ℕ} (a : Fin bL.size) : VT bS bL k := .inr (.inl a)
def twigV (bS bL : Kit) {k : ℕ} (i : Twig k) (a : Fin bS.size) : VT bS bL k := .inr (.inr (i,a))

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

def adjacency (bS bL : Kit) {k : ℕ} : VT bS bL k → VT bS bL k → Prop
  | .inl x,.inl y => coreAdj x y
  | .inl x,.inr (.inl a) => x=pathSupport 0 ∧ a=bL.port
  | .inr (.inl a),.inl x => x=pathSupport 0 ∧ a=bL.port
  | .inl x,.inr (.inr (j,a)) => x=supportOf j ∧ a=bS.port
  | .inr (.inr (j,a)),.inl x => x=supportOf j ∧ a=bS.port
  | .inr (.inl a),.inr (.inl b) => bL.A a b
  | .inr (.inr (j,a)),.inr (.inr (i,b)) => j=i ∧ bS.A a b
  | _,_ => False

instance decCore {k : ℕ} (u v : Core k) : Decidable (coreAdj u v) := by
  rcases u with a|(a|a) <;> rcases v with b|(b|b) <;>
    unfold coreAdj <;> infer_instance
instance decAdj (bS bL : Kit) {k : ℕ} (u v : VT bS bL k) : Decidable (adjacency bS bL u v) := by
  rcases u with a|(a|⟨j,a⟩) <;> rcases v with b|(b|⟨i,b⟩) <;> unfold adjacency <;> infer_instance

variable (bS bL : Kit)

private theorem core_symm {k : ℕ} {u v : Core k} (h : coreAdj u v) : coreAdj v u := by
  rcases u with a|(a|a) <;> rcases v with b|(b|b) <;> exact h

private theorem core_loop {k : ℕ} (u : Core k) : ¬coreAdj u u := by
  rcases u with a|(a|a) <;> exact id

def net (bS bL : Kit) (k : ℕ) : SimpleGraph (VT bS bL k) where
  Adj := adjacency bS bL
  symm := ⟨by
    rintro (a|(a|⟨j,a⟩)) (b|(b|⟨i,b⟩)) h
    · exact core_symm h
    · exact h
    · exact h
    · exact h
    · exact bL.aSymm h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,bS.aSymm h.2⟩⟩
  loopless := ⟨by
    rintro (a|(a|⟨j,a⟩)) h
    · exact core_loop _ h
    · exact bL.aLoop _ h
    · exact bS.aLoop _ h.2⟩

instance (bS bL : Kit) (k : ℕ) : DecidableRel (net bS bL k).Adj := fun _ _=>inferInstanceAs (Decidable (adjacency bS bL _ _))

theorem order_exact (k : ℕ) : Fintype.card (VT bS bL k)=3*k+1+bL.size+(3*k+2)*bS.size := by
  simp [Fintype.card_sum,Fintype.card_prod]
  ring


private theorem twig_degree {k : ℕ} (j : Twig k) (v : Fin bS.size) :
    (net bS bL k).degree ((twigV bS bL) j v)=3 := by
  let L : Finset (VT bS bL k) := (bS.G.neighborFinset v).image ((twigV bS bL) j)
  let R : Finset (VT bS bL k) := if v=bS.port then {(coreV bS bL) (supportOf j)} else ∅
  have P : (net bS bL k).neighborFinset ((twigV bS bL) j v)=L∪R := by
    ext x
    rw [(net bS bL k).mem_neighborFinset]
    have K (a : Fin bS.size) : a∈bS.G.neighborFinset v ↔ bS.A v a := bS.G.mem_neighborFinset v a
    rcases x with a|(a|⟨i,a⟩)
    · by_cases h : v=bS.port <;> simp [net,adjacency,coreV,twigV,L,R,h,eq_comm]
    · by_cases h : v=bS.port <;> simp [net,adjacency,coreV,twigV,L,R,h]
    · by_cases h : v=bS.port <;> simp [net,adjacency,coreV,twigV,L,R,h,K,eq_comm,and_comm]
  have dis : Disjoint L R := by
    by_cases h : v=bS.port
    · rw [Finset.disjoint_left]
      simp only [R,h,if_true,mem_singleton,L,mem_image]
      rintro x ⟨a,ha,eq⟩ rfl
      simp [twigV,coreV] at eq
    · simp [R,h]
  have C : L.card=bS.G.degree v := by
    have I : Function.Injective ((twigV bS bL) j) := fun _ _ e=>congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj e))
    rw [card_image_of_injective _ I,card_neighborFinset_eq_degree]
  rw [← card_neighborFinset_eq_degree,P,card_union_of_disjoint dis,C,bS.deg]
  by_cases h : v=bS.port <;> simp [R,h]

private theorem large_degree {k : ℕ} (v : Fin bL.size) :
    (net bS bL k).degree ((largeV bS bL) v)=3 := by
  let L : Finset (VT bS bL k) := (bL.G.neighborFinset v).image (largeV bS bL)
  let R : Finset (VT bS bL k) := if v=bL.port then {(coreV bS bL) (pathSupport 0)} else ∅
  have P : (net bS bL k).neighborFinset ((largeV bS bL) v)=L∪R := by
    ext x
    rw [(net bS bL k).mem_neighborFinset]
    have K (a : Fin bL.size) : a∈bL.G.neighborFinset v ↔ bL.A v a := bL.G.mem_neighborFinset v a
    rcases x with a|(a|⟨i,a⟩)
    · by_cases h : v=bL.port <;> simp [net,adjacency,coreV,largeV,L,R,h,eq_comm]
    · by_cases h : v=bL.port <;> simp [net,adjacency,coreV,largeV,L,R,h,K]
    · by_cases h : v=bL.port <;> simp [net,adjacency,coreV,largeV,L,R,h]
  have dis : Disjoint L R := by
    by_cases h : v=bL.port
    · rw [Finset.disjoint_left]
      simp only [R,h,if_true,mem_singleton,L,mem_image]
      rintro x ⟨a,ha,eq⟩ rfl
      simp [largeV,coreV] at eq
    · simp [R,h]
  have C : L.card=bL.G.degree v := by
    have I : Function.Injective (@largeV bS bL k) := fun _ _ e=>Sum.inl.inj (Sum.inr.inj e)
    rw [card_image_of_injective _ I,card_neighborFinset_eq_degree]
  rw [← card_neighborFinset_eq_degree,P,card_union_of_disjoint dis,C,bL.deg]
  by_cases h : v=bL.port <;> simp [R,h]

private theorem center_degree {k : ℕ} (i : Fin k) :
    (net bS bL k).degree ((coreV bS bL) (center i))=3 := by
  let a := (coreV bS bL) (pathSupport i.castSucc)
  let b := (coreV bS bL) (pathSupport i.succ)
  let c := (coreV bS bL) (extraSupport i)
  have hc : (net bS bL k).neighborFinset ((coreV bS bL) (center i))={a,b,c} := by
    ext x
    rw [(net bS bL k).mem_neighborFinset]
    rcases x with (j|(j|j))|(l|⟨j,l⟩)
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,pathSupport,extraSupport]
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,pathSupport,extraSupport]
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,pathSupport,extraSupport]
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,pathSupport,extraSupport]
    · rcases j with bt|(j|⟨j,bt⟩)
      · cases bt <;> simp [a,b,c,net,adjacency,coreV,center,pathSupport,extraSupport,supportOf]
      · simp [a,b,c,net,adjacency,coreV,center,pathSupport,extraSupport,supportOf,middleTwig]
      · simp [a,b,c,net,adjacency,coreV,center,pathSupport,extraSupport,supportOf]
  have bc : b≠c := by simp [b,c,coreV,pathSupport,extraSupport]
  have ab : a≠b := by simp [a,b,coreV,pathSupport,Fin.ext_iff]
  have ac : a≠c := by simp [a,c,coreV,pathSupport,extraSupport]
  rw [← card_neighborFinset_eq_degree,hc,
    card_insert_of_notMem (by simp [ab,ac]),card_pair bc]

private theorem extra_degree {k : ℕ} (i : Fin k) :
    (net bS bL k).degree ((coreV bS bL) (extraSupport i))=3 := by
  let a := (coreV bS bL) (center i)
  let b := (twigV bS bL) (extraTwig i false) bS.port
  let c := (twigV bS bL) (extraTwig i true) bS.port
  have hc : (net bS bL k).neighborFinset ((coreV bS bL) (extraSupport i))={a,b,c} := by
    ext x
    rw [(net bS bL k).mem_neighborFinset]
    rcases x with (j|(j|j))|(l|⟨j,l⟩)
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,twigV,extraTwig,extraSupport]
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,twigV,extraTwig,extraSupport]
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,twigV,extraTwig,extraSupport,eq_comm]
    · simp [a,b,c,net,adjacency,coreV,coreAdj,center,twigV,extraTwig,extraSupport,pathSupport]
    · rcases j with b₀|(j|⟨j,b₀⟩)
      · cases b₀ <;> simp [a,b,c,net,adjacency,coreV,center,pathSupport,twigV,extraTwig,extraSupport,supportOf]
      · simp [a,b,c,net,adjacency,coreV,center,pathSupport,twigV,extraTwig,extraSupport,supportOf,middleTwig]
      · cases b₀ <;> simp [a,b,c,net,adjacency,coreV,center,pathSupport,twigV,extraTwig,extraSupport,supportOf,eq_comm]
  have bc : b≠c := by simp [b,c,twigV,extraTwig]
  have ab : a≠b := by simp [a,b,coreV,twigV]
  have ac : a≠c := by simp [a,c,coreV,twigV]
  rw [← card_neighborFinset_eq_degree,hc,
    card_insert_of_notMem (by simp [ab,ac]),card_pair bc]

private def pLeft {k : ℕ} (i : Fin (k+1)) : VT bS bL k :=
  if h : i.val=0 then (twigV bS bL) (endTwig false) bS.port
  else (coreV bS bL) (center ⟨i.val-1,by omega⟩)

private def pRight {k : ℕ} (i : Fin (k+1)) : VT bS bL k :=
  if h : i.val=k then (twigV bS bL) (endTwig true) bS.port
  else (coreV bS bL) (center ⟨i.val,by omega⟩)

private def bud {k : ℕ} (i : Fin (k+1)) : VT bS bL k :=
  if h : i.val=0 then (largeV bS bL) bL.port else (twigV bS bL) (middleTwig ⟨i.val-1,by omega⟩) bS.port

private theorem path_degree {k : ℕ} (i : Fin (k+1)) :
    (net bS bL k).degree ((coreV bS bL) (pathSupport i))=3 := by
  have hc : (net bS bL k).neighborFinset ((coreV bS bL) (pathSupport i))={(pLeft bS bL) i,(pRight bS bL) i,(bud bS bL) i} := by
    ext x
    rw [(net bS bL k).mem_neighborFinset]
    rcases x with (j|(j|j))|(l|⟨q,l⟩)
    · by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [net,adjacency,coreV,coreAdj,pathSupport,center,twigV,largeV]
    · by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [net,adjacency,coreV,coreAdj,pathSupport,extraSupport,center,twigV,largeV]
    · have hJ := j.isLt
      by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [net,adjacency,coreV,coreAdj,pathSupport,center,twigV,largeV,
          Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] <;> omega
    · by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [net,adjacency,coreV,coreAdj,pathSupport,center,twigV,largeV,Fin.ext_iff,h0]
    · rcases q with bt|(q|⟨q,bt⟩)
      all_goals try cases bt
      all_goals by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
        (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
        (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
        (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
        simp [net,adjacency,coreV,coreAdj,pathSupport,center,twigV,largeV,Fin.ext_iff,
          endTwig,middleTwig,supportOf,extraTwig,extraSupport,h0,hk] <;> omega
  have left_ne_right : (pLeft bS bL) i≠(pRight bS bL) i := by
    by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
      (first | rw [pLeft,dif_pos h0] | rw [pLeft,dif_neg h0]) <;>
      (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
      simp [twigV,endTwig,coreV,center,Fin.ext_iff]; omega
  have left_ne_bud : (pLeft bS bL) i≠(bud bS bL) i := by
    by_cases h0 : i.val=0 <;>
      simp [pLeft,bud,h0,twigV,endTwig,middleTwig,largeV,coreV,center]
  have right_ne_bud : (pRight bS bL) i≠(bud bS bL) i := by
    by_cases h0 : i.val=0 <;> by_cases hk : i.val=k <;>
      (first | rw [pRight,dif_pos hk] | rw [pRight,dif_neg hk]) <;>
      (first | rw [bud,dif_pos h0] | rw [bud,dif_neg h0]) <;>
      simp [twigV,endTwig,middleTwig,largeV,coreV,center]
  rw [← card_neighborFinset_eq_degree,hc,
    card_insert_of_notMem (by simp [left_ne_right,left_ne_bud]),card_pair right_ne_bud]

theorem cubic (k : ℕ) (u : VT bS bL k) : (net bS bL k).degree u=3 := by
  rcases u with (i|(i|i))|(v|⟨j,v⟩)
  · exact (path_degree bS bL) i
  · exact (extra_degree bS bL) i
  · exact (center_degree bS bL) i
  · exact (large_degree bS bL) v
  · exact (twig_degree bS bL) j v


private theorem core_tf {k : ℕ} (a b c : Core k) :
    coreAdj a b → coreAdj a c → ¬coreAdj b c := by
  rcases a with x|(x|x) <;> rcases b with y|(y|y) <;> rcases c with z|(z|z) <;>
    simp [coreAdj]

theorem trianglefree (k : ℕ) (u v w : VT bS bL k) :
    (net bS bL k).Adj u v → (net bS bL k).Adj u w → ¬(net bS bL k).Adj v w := by
  rcases u with a|(a|⟨i,a⟩) <;> rcases v with b|(b|⟨j,b⟩) <;> rcases w with c|(c|⟨l,c⟩) <;>
    simp only [net,adjacency] <;> try tauto
  all_goals grind [core_tf,core_loop,Kit.aTri,Kit.aLoop,Kit.aSymm]


private theorem reach_small {k : ℕ} (j : Twig k) (v : Fin bS.size) :
    (net bS bL k).Reachable ((twigV bS bL) j bS.port) ((twigV bS bL) j v) := by
  induction n : bS.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=bS.port
    · subst v; exact .rfl
    · obtain ⟨e,lt⟩ := bS.parent_spec v h
      exact (ih (bS.level (bS.parent v)) (n ▸ lt) _ rfl).trans
        ((show (net bS bL k).Adj ((twigV bS bL) j (bS.parent v)) ((twigV bS bL) j v) from ⟨rfl,e⟩).reachable)

private theorem reach_large {k : ℕ} (v : Fin bL.size) :
    (net bS bL k).Reachable ((largeV bS bL) bL.port) ((largeV bS bL) v) := by
  induction n : bL.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v=bL.port
    · subst v; exact .rfl
    · obtain ⟨e,lt⟩ := bL.parent_spec v h
      exact (ih (bL.level (bL.parent v)) (n ▸ lt) _ rfl).trans
        ((show (net bS bL k).Adj ((largeV bS bL) (bL.parent v)) ((largeV bS bL) v) from e).reachable)

private theorem reach_ps {k : ℕ} (i : Fin (k+1)) :
    (net bS bL k).Reachable ((coreV bS bL) (pathSupport 0)) ((coreV bS bL) (pathSupport i)) := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => exact .rfl
  | succ j ih =>
    let q : Fin k := ⟨j,by omega⟩
    have H₀ : (net bS bL k).Adj ((coreV bS bL) (pathSupport q.castSucc)) ((coreV bS bL) (center q)) := Or.inl rfl
    have H₁ : (net bS bL k).Adj ((coreV bS bL) (center q)) ((coreV bS bL) (pathSupport q.succ)) := Or.inr rfl
    exact ((ih (by omega)).trans H₀.reachable).trans H₁.reachable

private theorem reach_center {k : ℕ} (i : Fin k) :
    (net bS bL k).Reachable ((coreV bS bL) (pathSupport 0)) ((coreV bS bL) (center i)) :=
  ((reach_ps bS bL) i.castSucc).trans ((show (net bS bL k).Adj ((coreV bS bL) (pathSupport i.castSucc)) ((coreV bS bL) (center i))
    from Or.inl rfl).reachable)

private theorem reach_core {k : ℕ} (u : Core k) :
    (net bS bL k).Reachable ((coreV bS bL) (pathSupport 0)) ((coreV bS bL) u) := by
  rcases u with j|(j|j)
  · exact (reach_ps bS bL) j
  · exact ((reach_center bS bL) j).trans ((show (net bS bL k).Adj ((coreV bS bL) (center j))
      ((coreV bS bL) (extraSupport j)) from rfl).reachable)
  · exact (reach_center bS bL) j

theorem connected (k : ℕ) : (net bS bL k).Connected := by
  have H (v : VT bS bL k) : (net bS bL k).Reachable ((coreV bS bL) (pathSupport 0)) v := by
    rcases v with a|(a|⟨j,a⟩)
    · exact (reach_core bS bL) a
    · exact ((show (net bS bL k).Adj ((coreV bS bL) (pathSupport 0)) ((largeV bS bL) bL.port) from ⟨rfl,rfl⟩).reachable).trans
        ((reach_large bS bL) a)
    · exact (((reach_core bS bL) (supportOf j)).trans ((show (net bS bL k).Adj ((coreV bS bL) (supportOf j)) ((twigV bS bL) j bS.port)
        from ⟨rfl,rfl⟩).reachable)).trans ((reach_small bS bL) j a)
  exact SimpleGraph.Connected.mk fun u v=>(H u).symm.trans (H v)


abbrev Tag (k : ℕ) := Fin k ⊕ (Unit ⊕ Twig k)
def mark {k : ℕ} : VT bS bL k → Option (Tag k)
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

private theorem mark_adj {k : ℕ} {u v : VT bS bL k} (e : (net bS bL k).Adj u v)
    {a b : Tag k} (ha : (mark bS bL) u=some a) (hb : (mark bS bL) v=some b) : a=b := by
  rcases u with (i|(i|i))|(c|⟨j,c⟩) <;> rcases v with (i'|(i'|i'))|(c'|⟨j',c'⟩) <;>
    simp [net,adjacency,mark,coreAdj,pathSupport] at ha hb e
  all_goals first
    | exact False.elim (support_not_center j' i e.1.symm)
    | exact False.elim (support_not_center j i' e.1.symm)
    | rw [←ha,←hb,e.1]
    | rw [←ha,←hb]

def Cluster {k : ℕ} (a : Tag k) : Finset (VT bS bL k) :=
  univ.filter (fun v=>(mark bS bL) v=some a)

private theorem c_center {k : ℕ} (i : Fin k) : ((Cluster bS bL) (Sum.inl i : Tag k)).card=1 := by
  have E : (Cluster bS bL) (Sum.inl i : Tag k)={(coreV bS bL) (center i)} := by
    ext x
    simp only [Cluster,mem_filter,mem_univ,true_and]
    rcases x with (a|(a|a))|(a|⟨j,a⟩) <;> simp [Cluster,mark,coreV,center]
  rw [E,card_singleton]

private theorem c_large (k : ℕ) : ((Cluster bS bL) (Sum.inr (.inl ()) : Tag k)).card=bL.size := by
  have E : (Cluster bS bL) (Sum.inr (.inl ()) : Tag k)=(univ : Finset (Fin bL.size)).image (largeV bS bL) := by
    ext x
    simp only [Cluster,mem_filter,mem_univ,true_and]
    rcases x with (a|(a|a))|(a|⟨j,a⟩) <;> simp [Cluster,mark,largeV]
  have h : Function.Injective (@largeV bS bL k) := fun _ _ e=>Sum.inl.inj (Sum.inr.inj e)
  rw [E,card_image_of_injective _ h,card_univ,Fintype.card_fin]

private theorem c_twig {k : ℕ} (j : Twig k) : ((Cluster bS bL) (Sum.inr (.inr j) : Tag k)).card=bS.size := by
  have E : (Cluster bS bL) (Sum.inr (.inr j) : Tag k)=(univ : Finset (Fin bS.size)).image ((twigV bS bL) j) := by
    ext x
    simp only [Cluster,mem_filter,mem_univ,true_and]
    rcases x with (a|(a|a))|(a|⟨i,a⟩) <;> simp [Cluster,mark,twigV,eq_comm]
  have h : Function.Injective ((twigV bS bL) j) := fun _ _ e=>congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj e))
  rw [E,card_image_of_injective _ h,card_univ,Fintype.card_fin]

private theorem edge_iff {k : ℕ} (e : Finset (VT bS bL k)) :
    e∈MatchingTotal.edges (net bS bL k) ↔ ∃ x y,(net bS bL k).Adj x y ∧ e={x,y} := by
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,(net bS bL k).mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,e,rfl⟩
    exact mem_image.mpr ⟨s(x,y),(net bS bL k).mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

def EdgeCover {k : ℕ} (S : Finset (Finset (VT bS bL k))) : Prop :=
  S⊆MatchingTotal.edges (net bS bL k) ∧ ∀ v,∃ e∈S,v∈e

def bucket {k : ℕ} (S : Finset (Finset (VT bS bL k))) (c : Tag k) :
    Finset (Finset (VT bS bL k)) := S.filter (fun e => ∃ x∈e,(mark bS bL) x=some c)

private theorem bucket_sub {k : ℕ} (S : Finset (Finset (VT bS bL k))) (c : Tag k) :
    (bucket bS bL) S c⊆S := filter_subset _ _

private theorem bucket_dis {k : ℕ} {S : Finset (Finset (VT bS bL k))}
    (h : (EdgeCover bS bL) S) {c d : Tag k} (ne : c≠d) :
    Disjoint ((bucket bS bL) S c) ((bucket bS bL) S d) := by
  rw [Finset.disjoint_left]
  intro e ec ed
  obtain ⟨eS,x,hx,hxc⟩ := mem_filter.mp ec
  obtain ⟨_,y,hy,hyd⟩ := mem_filter.mp ed
  obtain ⟨a,b,ab,rfl⟩ := ((edge_iff bS bL) _).mp (h.1 eS)
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ne (Option.some.inj (hxc.symm.trans hyd))
  · exact ne ((mark_adj bS bL) ab hxc hyd)
  · exact ne ((mark_adj bS bL) ab.symm hxc hyd)
  · exact ne (Option.some.inj (hxc.symm.trans hyd))

private theorem bucket_size {k : ℕ} {S : Finset (Finset (VT bS bL k))}
    (h : (EdgeCover bS bL) S) (c : Tag k) : ((Cluster bS bL) c).card ≤ 2*((bucket bS bL) S c).card := by
  have sub : (Cluster bS bL) c⊆((bucket bS bL) S c).biUnion id := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := h.2 x
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,x,hxe,(mem_filter.mp hx).2⟩,hxe⟩
  have H := card_biUnion_le_card_mul ((bucket bS bL) S c) id 2 (fun e he=>by
    obtain ⟨a,b,ab,rfl⟩ := ((edge_iff bS bL) e).mp (h.1 ((bucket_sub bS bL) S c he))
    exact (card_pair ab.ne).le)
  exact (card_le_card sub).trans (by simpa [Nat.mul_comm] using H)

def charge {k : ℕ} : Tag k→ℕ
  | .inl _ => 1
  | .inr (.inl _) => (bL.size+1)/2
  | .inr (.inr _) => (bS.size+1)/2

private theorem charge_sum (k : ℕ) : (∑ c : Tag k, (charge bS bL) c)=k+(bL.size+1)/2+(3*k+2)*((bS.size+1)/2) := by
  simp [Fintype.sum_sum_type,charge,Fintype.card_sum,Fintype.card_prod]
  ring

theorem cover_lower {k : ℕ} {S : Finset (Finset (VT bS bL k))} (h : (EdgeCover bS bL) S) :
    k+(bL.size+1)/2+(3*k+2)*((bS.size+1)/2) ≤ S.card := by
  classical
  have each (c : Tag k) : (charge bS bL) c≤((bucket bS bL) S c).card := by
    have H := (bucket_size bS bL) h c
    rcases c with i|(u|j)
    · rw [c_center] at H
      change 1≤_
      omega
    · cases u
      rw [c_large] at H
      change (bL.size+1)/2≤_
      omega
    · rw [c_twig] at H
      change (bS.size+1)/2≤_
      omega
  have card : ((univ : Finset (Tag k)).biUnion ((bucket bS bL) S)).card =
      ∑ c : Tag k,((bucket bS bL) S c).card := by
    apply card_biUnion
    intro x hx y hy ne
    exact (bucket_dis bS bL) h ne
  have K : ((univ : Finset (Tag k)).biUnion ((bucket bS bL) S)) ⊆ S := by
    intro e he
    obtain ⟨c,_,hb⟩ := mem_biUnion.mp he
    exact (bucket_sub bS bL) S c hb
  calc
    _ = ∑ c : Tag k,(charge bS bL) c := ((charge_sum bS bL) k).symm
    _ ≤ ∑ c : Tag k,((bucket bS bL) S c).card := sum_le_sum fun c _=>each c
    _ = _ := card.symm
    _ ≤ _ := card_le_card K


#print axioms order_exact
#print axioms connected
#print axioms cubic
#print axioms trianglefree
#print axioms cover_lower
end Graft
end CubicAttachment
