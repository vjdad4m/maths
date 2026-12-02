import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-! A chain of diamonds between two small claw-free caps. -/
namespace ClawRegularTriameter.DiamondChain
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

abbrev T := Fin 9
abbrev D := Fin 4

private def tMask : T→ℕ := ![70,21,35,176,42,28,385,328,192]
private def dMask : D→ℕ := ![12,12,11,7]
def cap : SimpleGraph T where
  Adj a b := (tMask a).testBit b.val=true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
def diamond : SimpleGraph D where
  Adj a b := (dMask a).testBit b.val=true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel cap.Adj := fun a b=>inferInstanceAs (Decidable ((tMask a).testBit b.val=true))
instance : DecidableRel diamond.Adj := fun a b=>inferInstanceAs (Decidable ((dMask a).testBit b.val=true))
@[simp] theorem cap_degrees : ∀ a,cap.degree a=(if a=8 then 2 else 3) := by decide
@[simp] theorem diamond_degrees : ∀ a,diamond.degree a=(if a=0 ∨ a=1 then 2 else 3) := by decide
theorem cap_triangle : ∀ a : T,∃ b c : T,cap.Adj a b ∧ cap.Adj a c ∧ cap.Adj b c := by decide
theorem diamond_triangle : ∀ a : D,∃ b c : D,diamond.Adj a b ∧ diamond.Adj a c ∧ diamond.Adj b c := by decide
private def tParent : T→T := ![1,1,1,4,1,2,0,3,6]
def tHeight : T→ℕ := ![1,0,1,2,1,2,2,3,3]
def dHeight : D→ℕ := ![0,2,1,1]
private theorem tParent_valid :
    ∀ a : T,a≠1 → cap.Adj (tParent a) a ∧ tHeight (tParent a)<tHeight a := by decide

private theorem tReach (v : T) : cap.Reachable 1 v := by
  induction n : tHeight v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases vv : v=1
    · subst v; exact .rfl
    · obtain ⟨e,lt⟩ := tParent_valid v vv
      exact (ih (tHeight (tParent v)) (n ▸ lt) _ rfl).trans e.reachable

theorem cap_conn : cap.Connected := ⟨fun a b=>(tReach a).symm.trans (tReach b)⟩

private theorem dReach (v : D) : diamond.Reachable 0 v := by
  fin_cases v
  · exact .rfl
  · exact (show diamond.Adj 0 2 by decide).reachable.trans (show diamond.Adj 2 1 by decide).reachable
  · exact (show diamond.Adj 0 2 by decide).reachable
  · exact (show diamond.Adj 0 3 by decide).reachable

theorem diamond_conn : diamond.Connected := ⟨fun a b=>(dReach a).symm.trans (dReach b)⟩

abbrev Vertex (k : ℕ) := T ⊕ ((Fin k × D) ⊕ T)
def L {k : ℕ} (a : T) : Vertex k := .inl a
def R {k : ℕ} (a : T) : Vertex k := .inr (.inr a)
def mid {k : ℕ} (i : Fin k) (v : D) : Vertex k := .inr (.inl (i,v))

def inAdj {k : ℕ} : Vertex k→Vertex k→Prop
  | .inl a,.inl b => cap.Adj a b
  | .inr (.inr a),.inr (.inr b) => cap.Adj a b
  | .inr (.inl (i,a)),.inr (.inl (j,b)) => i=j ∧ diamond.Adj a b
  | _,_ => False

def inside (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := inAdj
  symm := ⟨by
    rintro (a|(⟨i,a⟩|a)) (b|(⟨j,b⟩|b)) h
    all_goals first | exact h | exact h.symm | exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a|(⟨i,a⟩|a)) h
    · exact cap.loopless.irrefl a h
    · exact diamond.loopless.irrefl a h.2
    · exact cap.loopless.irrefl a h⟩

def leftEnd {k : ℕ} (i : Fin (k+1)) : Vertex k :=
  if h : i.val=0 then L 8 else mid ⟨i.val-1,by have := i.isLt; omega⟩ 1

def rightEnd {k : ℕ} (i : Fin (k+1)) : Vertex k :=
  if h : i.val=k then R 8 else mid ⟨i.val,by have := i.isLt; omega⟩ 0

@[simp] theorem left_zero (k : ℕ) : leftEnd (0:Fin (k+1))=(L 8 : Vertex k) := by simp [leftEnd]
@[simp] theorem right_last (k : ℕ) : rightEnd (Fin.last k)=(R 8 : Vertex k) := by simp [rightEnd]
@[simp] theorem left_succ {k} (i : Fin k) : leftEnd i.succ=mid i 1 := by
  simp [leftEnd,Fin.val_succ]
@[simp] theorem right_cast {k} (i : Fin k) : rightEnd i.castSucc=mid i 0 := by
  have E : i.val≠k := by have := i.isLt; omega
  simp [rightEnd,E]

theorem left_inj (k : ℕ) : Function.Injective (leftEnd (k:=k)) := by
  intro i j e
  unfold leftEnd at e
  split at e <;> split at e
  · apply Fin.ext; omega
  · cases e
  · cases e
  · have H : i.val-1=j.val-1 := by simpa [mid,Fin.ext_iff] using e
    apply Fin.ext; omega
theorem right_inj (k : ℕ) : Function.Injective (rightEnd (k:=k)) := by
  intro i j e
  unfold rightEnd at e
  split at e <;> split at e
  · apply Fin.ext; omega
  · cases e
  · cases e
  · apply Fin.ext; simpa [mid,Fin.ext_iff] using e

theorem end_sep {k : ℕ} (i j : Fin (k+1)) : leftEnd i≠rightEnd j := by
  unfold leftEnd rightEnd
  split <;> split <;> simp [L,R,mid]

def outAdj {k : ℕ} (u v : Vertex k) : Prop :=
  ∃ i : Fin (k+1),(u=leftEnd i ∧ v=rightEnd i) ∨ (u=rightEnd i ∧ v=leftEnd i)

def outside (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := outAdj
  symm := ⟨by
    rintro u v ⟨i,h|h⟩
    · exact ⟨i,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨i,Or.inl ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨i,h|h⟩
    · exact end_sep i i (h.1.symm.trans h.2)
    · exact end_sep i i (h.2.symm.trans h.1)⟩

def net (k : ℕ) : SimpleGraph (Vertex k) := inside k ⊔ outside k

theorem in_external_false {k : ℕ} (i : Fin (k+1)) : ¬inAdj (leftEnd i) (rightEnd i) := by
  unfold leftEnd rightEnd
  split
  · split <;> exact id
  · split
    · exact id
    · rintro ⟨same,e⟩
      have z := congrArg Fin.val same
      have p : 0<i.val := by omega
      change i.val-1=i.val at z
      omega

theorem out_link {k : ℕ} (i : Fin (k+1)) : (net k).Adj (leftEnd i) (rightEnd i) :=
  Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩

theorem l_in {k : ℕ} {a b : T} (h : cap.Adj a b) : (net k).Adj (L a) (L b) := Or.inl h
theorem r_in {k : ℕ} {a b : T} (h : cap.Adj a b) : (net k).Adj (R a) (R b) := Or.inl h
theorem d_in {k : ℕ} (j : Fin k) {a b : D} (h : diamond.Adj a b) :
    (net k).Adj (mid j a) (mid j b) := Or.inl ⟨rfl,h⟩

def l_hom (k : ℕ) : cap →g net k := ⟨L,fun h=>l_in h⟩
def r_hom (k : ℕ) : cap →g net k := ⟨R,fun h=>r_in h⟩
def d_hom {k : ℕ} (i : Fin k) : diamond →g net k := ⟨mid i,fun h=>d_in i h⟩

theorem conn (k : ℕ) : (net k).Connected := by
  have D (i : Fin k) : (net k).Reachable (L 8) (mid i 0) := by
    induction n : i.val using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases zero : i.val=0
      · have ie : i.castSucc=0 := Fin.ext zero
        have H := (out_link i.castSucc).reachable
        rw [right_cast,ie,left_zero] at H
        exact H
      · let j : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
        have e1 := ih j.val (by dsimp [j]; omega) j rfl
        have e2 := (diamond_conn 0 1).map (d_hom j)
        have eq : j.succ=i.castSucc := Fin.ext (by dsimp [j]; omega)
        have H := (out_link j.succ).reachable
        rw [left_succ,eq,right_cast] at H
        exact e1.trans (e2.trans H)
  have LtoR : (net k).Reachable (L 8) (R 8) := by
    by_cases zero : k=0
    · subst k
      have H := (out_link (0:Fin (0+1))).reachable
      rw [left_zero,show (0:Fin (0+1))=Fin.last 0 from Fin.ext rfl,right_last] at H
      exact H
    · let i : Fin k := ⟨k-1,by omega⟩
      have eq : i.succ=Fin.last k := Fin.ext (by dsimp [i]; omega)
      have H := (out_link i.succ).reachable
      rw [left_succ,eq,right_last] at H
      exact (D i).trans (((diamond_conn 0 1).map (d_hom i)).trans H)
  apply (connected_iff_exists_forall_reachable (G:=net k)).mpr
  refine ⟨L 8,?_⟩
  rintro (a|(⟨i,a⟩|a))
  · exact (cap_conn 8 a).map (l_hom k)
  · exact (D i).trans ((diamond_conn 0 a).map (d_hom i))
  · exact LtoR.trans ((cap_conn 8 a).map (r_hom k))

#print axioms conn
end ClawRegularTriameter.DiamondChain
