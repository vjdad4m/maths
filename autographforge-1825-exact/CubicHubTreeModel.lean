import CubicCoverMatchingModel
import Mathlib.Algebra.BigOperators.Fin

namespace CubicHubTreeModel
open Finset SimpleGraph
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

/-- Spine hubs, and one additional hub for each connector triangle. -/
abbrev Hub (t : ℕ) := Fin (t+1) ⊕ Fin t

/-- One leaf cap per spine hub, one extra at each end, and two per pendant hub. -/
abbrev Leaf (t : ℕ) := (Fin (t+1) ⊕ Bool) ⊕ (Fin t × Bool)
abbrev V (t : ℕ) := Hub t ⊕ ((Fin t × Fin 3) ⊕ (Leaf t × Fin 9))

def triHub {t : ℕ} (c : Fin t) (p : Fin 3) : Hub t :=
  if p=0 then .inl c.castSucc else if p=1 then .inl c.succ else .inr c

def leafHub {t : ℕ} : Leaf t→Hub t
  | .inl (.inl s) => .inl s
  | .inl (.inr false) => .inl 0
  | .inl (.inr true) => .inl (Fin.last t)
  | .inr (c,_) => .inr c

def localLink (a b : Fin 9) : Prop :=
  (a=0 ∧ b=3) ∨ (a=1 ∧ b=6) ∨ (a=4 ∧ b=7) ∨ (a=5 ∧ b=8)

instance (a b : Fin 9) : Decidable (localLink a b) := by unfold localLink; infer_instance

def localAdj (a b : Fin 9) : Prop :=
  a≠b ∧ (a.val/3=b.val/3 ∨ localLink a b ∨ localLink b a)

instance (a b : Fin 9) : Decidable (localAdj a b) := by unfold localAdj; infer_instance

private theorem local_symm (a b : Fin 9) : localAdj a b → localAdj b a := by
  rintro ⟨n,s|s|s⟩
  · exact ⟨n.symm,.inl s.symm⟩
  · exact ⟨n.symm,.inr (.inr s)⟩
  · exact ⟨n.symm,.inr (.inl s)⟩

def cap : SimpleGraph (Fin 9) where
  Adj := localAdj
  symm := ⟨local_symm⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel cap.Adj := fun a b=>inferInstanceAs (Decidable (localAdj a b))

def spine {t : ℕ} (i : Fin (t+1)) : V t := .inl (.inl i)
def pendant {t : ℕ} (i : Fin t) : V t := .inl (.inr i)
def tri {t : ℕ} (c : Fin t) (p : Fin 3) : V t := .inr (.inl (c,p))
def leaf {t : ℕ} (c : Leaf t) (p : Fin 9) : V t := .inr (.inr (c,p))

def adj {t : ℕ} : V t→V t→Prop
  | .inl _,.inl _ => False
  | .inl h,.inr (.inl (c,p)) => h=triHub c p
  | .inr (.inl (c,p)),.inl h => h=triHub c p
  | .inl h,.inr (.inr (c,p)) => h=leafHub c ∧ p=2
  | .inr (.inr (c,p)),.inl h => h=leafHub c ∧ p=2
  | .inr (.inl (c,p)),.inr (.inl (d,q)) => c=d ∧ p≠q
  | .inr (.inr (c,p)),.inr (.inr (d,q)) => c=d ∧ localAdj p q
  | _,_ => False

private theorem adj_symm {t : ℕ} (a b : V t) : adj a b→adj b a := by
  rcases a with a|⟨a,p⟩|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩|⟨b,q⟩
  all_goals try exact id
  · rintro ⟨e,ne⟩
    exact ⟨e.symm,ne.symm⟩
  · rintro ⟨e,z⟩
    exact ⟨e.symm,local_symm _ _ z⟩

def G (t : ℕ) : SimpleGraph (V t) where
  Adj := adj
  symm := ⟨adj_symm⟩
  loopless := ⟨fun a e=>by
    rcases a with a|⟨a,p⟩|⟨a,p⟩
    · exact e
    · exact e.2 rfl
    · exact e.2.1 rfl⟩

instance (t : ℕ) : DecidableRel (G t).Adj := fun a b=>by
  change Decidable (adj a b)
  rcases a with a|⟨a,p⟩|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩|⟨b,q⟩
  all_goals simp only [adj]; infer_instance

theorem spine_arc_left {t : ℕ} (c : Fin t) : (G t).Adj (spine c.castSucc) (tri c 0) := by
  change (Sum.inl c.castSucc : Hub t)=triHub c 0
  simp [triHub]

theorem spine_arc_right {t : ℕ} (c : Fin t) : (G t).Adj (tri c 1) (spine c.succ) := by
  change (Sum.inl c.succ : Hub t)=triHub c 1
  simp [triHub]

theorem inner_tri {t : ℕ} (c : Fin t) {p q : Fin 3} (h : p≠q) :
    (G t).Adj (tri c p) (tri c q) := ⟨rfl,h⟩

private theorem cap_degrees : ∀ v : Fin 9,cap.degree v=(if v=2 then 2 else 3) := by decide +kernel

private def capParent : Fin 9→Fin 9
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 0
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | 7 => 6
  | _ => 6

private def capRank : Fin 9→ℕ
  | 2 => 0
  | 0 | 1 => 1
  | 3 | 6 => 2
  | _ => 3

private theorem cap_step : ∀ v : Fin 9,v≠2→cap.Adj v (capParent v) ∧ capRank (capParent v)<capRank v :=
  by decide +kernel

private theorem local_cap_reachable (x : Fin 9) : cap.Reachable x 2 := by
  have f (r : ℕ) : ∀ v,capRank v=r → cap.Reachable v 2 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro v h
      by_cases e : v=2
      · subst v; exact Reachable.refl _
      · obtain ⟨a,b⟩ := cap_step v e
        exact a.reachable.trans (ih _ (h ▸ b) _ rfl)
  exact f _ x rfl

theorem connected (t : ℕ) : (G t).Connected := by
  have sr (n : ℕ) : ∀ j : Fin (t+1),j.val=n → (G t).Reachable (spine 0) (spine j) := by
    induction n with
    | zero =>
      intro j eq
      have e : j=0 := Fin.ext eq
      exact e.symm ▸ .rfl
    | succ n ih =>
      intro j v
      let c : Fin t := ⟨n,by have := j.isLt; omega⟩
      have q : c.succ=j := Fin.ext v.symm
      rw [←q]
      exact (ih c.castSucc rfl).trans ((spine_arc_left c).reachable.trans
        ((inner_tri c (by decide : (0:Fin 3)≠1)).reachable.trans (spine_arc_right c).reachable))
  have tr (c : Fin t) (p : Fin 3) : (G t).Reachable (spine 0) (tri c p) := by
    have z := (sr _ c.castSucc rfl).trans (spine_arc_left c).reachable
    by_cases e : p=0
    · simpa [e] using z
    · exact z.trans (inner_tri c (Ne.symm e)).reachable
  have hr (h : Hub t) : (G t).Reachable (spine 0) (.inl h) := by
    rcases h with s|c
    · exact sr _ s rfl
    · exact (tr c 2).trans (show (G t).Adj (tri c 2) (pendant c) from by
        change (Sum.inr c : Hub t)=triHub c 2
        simp [triHub]).reachable
  have lr (c : Leaf t) (p : Fin 9) : (G t).Reachable (spine 0) (leaf c p) := by
    let e : cap →g G t := ⟨leaf c,fun h=>⟨rfl,h⟩⟩
    have h : (G t).Adj (.inl (leafHub c)) (leaf c 2) := ⟨rfl,rfl⟩
    exact (hr _).trans (h.reachable.trans ((local_cap_reachable p).symm.map e))
  have all (v : V t) : (G t).Reachable (spine 0) v := by
    rcases v with h|⟨c,p⟩|⟨c,p⟩
    · exact hr h
    · exact tr c p
    · exact lr c p
  exact ⟨fun a b=>(all a).symm.trans (all b)⟩

#print axioms connected
end CubicHubTreeModel
