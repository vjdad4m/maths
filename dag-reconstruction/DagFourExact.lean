import DagFiveMemo
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open DagPathSquare

namespace DagFourExact

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev fg := DagFiveMemo.graph
abbrev pack := DagFiveMemo.pack

theorem mask_is_dag (m : Fin (2^6)) : WellFounded (fun i j => fg m i j = true) := by
  apply wf_of_forward
  intro i j h
  by_contra e
  simp [DagFiveMemo.graph,e] at h

def degreePair (G : Graph 3) (v : Fin 3) : Nat :=
  (∑ w, wt (G w v)) + 3*(∑ w, wt (G v w))

theorem degreePair_iso {G H : Graph 3} (σ : Equiv.Perm (Fin 3))
    (h : ∀ i j, G i j = H (σ i) (σ j)) (v : Fin 3) :
    degreePair G v = degreePair H (σ v) := by
  unfold degreePair
  simp only [h]
  rw [Equiv.sum_comp σ (fun w => wt (H w (σ v))),
    Equiv.sum_comp σ (fun w => wt (H (σ v) w))]

def cardWord (G : Graph 3) : Nat :=
  ((∑ v, (64 : Nat) ^ degreePair G v) +
  ∑ v, ∑ w, if G v w then (64 : Nat) ^ (9+9*degreePair G v+degreePair G w) else 0) % 65521

theorem cardWord_iso {G H : Graph 3} (h : Iso G H) : cardWord G = cardWord H := by
  obtain ⟨σ,hs⟩ := h
  have hd := degreePair_iso σ hs
  unfold cardWord
  apply congrArg (fun x : Nat => x % 65521)
  simp only [hd,hs]
  congr 1
  · exact Equiv.sum_comp σ (fun v => (64 : Nat) ^ degreePair H v)
  · calc
      _ = ∑ v, ∑ w, if H (σ v) w then (64 : Nat) ^
          (9+9*degreePair H (σ v)+degreePair H w) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        exact Equiv.sum_comp σ (fun w => if H (σ v) w then
          (64 : Nat) ^ (9+9*degreePair H (σ v)+degreePair H w) else 0)
      _ = _ := Equiv.sum_comp σ (fun v => ∑ w, if H v w then
          (64 : Nat) ^ (9+9*degreePair H v+degreePair H w) else 0)

def key (G : Graph 4) : Nat :=
  (∑ p, (cardWord (card G p)+11)^7) % 65521

theorem key_eq {G H : Graph 4} (d : SameDeck G H) : key G = key H := by
  obtain ⟨π,hπ⟩ := d
  unfold key
  apply congrArg (fun x : Nat => x % 65521)
  calc
    _ = ∑ p, (cardWord (card H (π p))+11)^7 :=
      Finset.sum_congr rfl (fun p _ => congrArg (fun x : Nat => (x+11)^7) (cardWord_iso (hπ p)))
    _ = _ := Equiv.sum_comp π (fun p => (cardWord (card H p)+11)^7)

def perm3 (k : Nat) : Equiv.Perm (Fin 3) :=
  (Equiv.swap 2 (Fin.ofNat 3 (k % 3))).trans
    (Equiv.swap 1 (Fin.ofNat 3 (k / 3 % 2)))

def perm4 (k : Nat) : Equiv.Perm (Fin 4) :=
  ((Equiv.swap 3 (Fin.ofNat 4 (k % 4))).trans
    (Equiv.swap 2 (Fin.ofNat 4 (k / 4 % 3)))).trans
    (Equiv.swap 1 (Fin.ofNat 4 (k / 12 % 2)))

def reps : Array Nat := #[0, 1, 1, 3, 1, 5, 6, 7, 1, 3, 3, 11, 12, 13, 14, 15, 1, 5, 12, 13, 3, 21, 14, 23, 6, 7, 14, 15, 14, 23, 30, 31, 1, 12, 5, 13, 5, 37, 38, 39, 6, 14, 7, 15, 44, 45, 46, 47, 6, 44, 44, 51, 7, 53, 46, 55, 56, 57, 57, 59, 57, 61, 62, 63]
def wits : Array Nat := #[0, 22, 17, 19, 0, 23, 11, 23, 18, 18, 17, 17, 10, 23, 23, 23, 2, 22, 11, 22, 0, 22, 11, 23, 10, 22, 22, 22, 10, 22, 10, 22, 4, 7, 17, 17, 0, 23, 11, 23, 5, 17, 17, 17, 23, 23, 23, 23, 0, 7, 11, 19, 0, 23, 11, 23, 3, 23, 19, 19, 3, 23, 11, 23]
def keys : Array Nat := #[26381, 37262, 37262, 58448, 37262, 61296, 24398, 14961, 37262, 58448, 58448, 24418, 48143, 16961, 45584, 46452, 37262, 61296, 48143, 16961, 58448, 30114, 45584, 49300, 24398, 14961, 45584, 46452, 45584, 49300, 43025, 13270, 37262, 48143, 61296, 16961, 61296, 19809, 61585, 52148, 24398, 45584, 14961, 46452, 48432, 17250, 15250, 16118, 24398, 48432, 48432, 17250, 14961, 52148, 15250, 18966, 53310, 43873, 43873, 44741, 43873, 47589, 10691, 46457]

def can (x : Fin (2^6)) : Fin (2^6) := Fin.ofNat _ (reps[x.val]?.getD 0)
def cached (x : Fin (2^6)) : Nat := keys[x.val]?.getD 0

theorem cache_eq (x : Fin (2^6)) : cached x = key (fg x) := by
  fin_cases x <;> decide

def pWitness (x : Fin (2^6)) : Equiv.Perm (Fin 4) := perm4 (wits[x.val]?.getD 0)

theorem certRep (x : Fin (2^6)) :
    ∀ i j : Fin 4, fg x i j = fg (can x) (pWitness x i) (pWitness x j) := by
  fin_cases x <;> decide

abbrev Allowed (a b : Fin (2^6)) : Prop :=
  a = b ∨ (a = 39 ∧ b = 53) ∨ (a = 53 ∧ b = 39) ∨
    (a = 45 ∧ b = 51) ∨ (a = 51 ∧ b = 45)

theorem collision_hash (a : Fin (2^6)) :
    ∀ b : Fin (2^6), cached a = cached b → Allowed (can a) (can b) := by
  fin_cases a <;> decide

theorem iso_trans {G H K : Graph n} (g : Iso G H) (h : Iso H K) : Iso G K := by
  obtain ⟨s,hs⟩ := g
  obtain ⟨t,ht⟩ := h
  exact ⟨s.trans t,fun i j => (hs i j).trans (ht (s i) (s j))⟩

abbrev Obstruction (G H : Graph 4) : Prop :=
  (Iso G (fg 39) ∧ Iso H (fg 53)) ∨
  (Iso G (fg 53) ∧ Iso H (fg 39)) ∨
  (Iso G (fg 45) ∧ Iso H (fg 51)) ∨
  (Iso G (fg 51) ∧ Iso H (fg 45))

theorem forward_collision_cases {G H : Graph 4} (g : Forward G) (h : Forward H)
    (d : SameDeck G H) : Iso G H ∨ Obstruction G H := by
  have gfinish : Iso G (fg (can (pack G))) := by
    refine ⟨pWitness (pack G),?_⟩
    simpa only [DagFiveMemo.unpack G g] using certRep (pack G)
  have hfinish : Iso H (fg (can (pack H))) := by
    refine ⟨pWitness (pack H),?_⟩
    simpa only [DagFiveMemo.unpack H h] using certRep (pack H)
  have k : cached (pack G) = cached (pack H) := by
    rw [cache_eq,cache_eq]
    change key (DagFiveMemo.graph (DagFiveMemo.pack G)) = key (DagFiveMemo.graph (DagFiveMemo.pack H))
    rw [DagFiveMemo.unpack G g,DagFiveMemo.unpack H h]
    exact key_eq d
  rcases collision_hash (pack G) (pack H) k with eq | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · rw [eq] at gfinish
    exact Or.inl (iso_trans gfinish (iso_symm_dag hfinish))
  · exact Or.inr (Or.inl ⟨a ▸ gfinish,b ▸ hfinish⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a ▸ gfinish,b ▸ hfinish⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a ▸ gfinish,b ▸ hfinish⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a ▸ gfinish,b ▸ hfinish⟩)))

theorem collision_cases {G H : Graph 4} (d : SameDeck G H)
    (g : WellFounded (fun i j => G i j = true)) : Iso G H ∨ Obstruction G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3 ≤ 3) d g
  obtain ⟨σ,gF⟩ := topological_numbering G g
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have gg : Iso G (rename G σ) := ⟨σ.symm,fun i j => by simp [rename]⟩
  have hh : Iso H (rename H ρ) := ⟨ρ.symm,fun i j => by simp [rename]⟩
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ d)))
  have out := forward_collision_cases gF hF d'
  rcases out with eq | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (iso_trans gg (iso_trans eq (iso_symm_dag hh)))
  · exact Or.inr (Or.inl ⟨iso_trans gg a,iso_trans hh b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨iso_trans gg a,iso_trans hh b⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨iso_trans gg a,iso_trans hh b⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨iso_trans gg a,iso_trans hh b⟩)))

theorem pair39 : SameDeck (fg 39) (fg 53) ∧ ¬ Iso (fg 39) (fg 53) := by
  refine ⟨⟨perm4 1,fun p => ?_⟩,?_⟩
  · let w : Fin 4 → Nat := fun j => #[5,5,1,5][j.val]?.getD 0
    refine ⟨perm3 (w p),?_⟩
    revert p
    decide
  · intro h
    have ne : DagFive.cardWord (fg 39) ≠ DagFive.cardWord (fg 53) := by decide
    exact ne (DagFive.cardWord_iso h)

theorem pair45 : SameDeck (fg 45) (fg 51) ∧ ¬ Iso (fg 45) (fg 51) := by
  refine ⟨⟨perm4 2,fun p => ?_⟩,?_⟩
  · let w : Fin 4 → Nat := fun j => #[5,2,4,5][j.val]?.getD 0
    refine ⟨perm3 (w p),?_⟩
    revert p
    decide
  · intro h
    have ne : DagFive.cardWord (fg 45) ≠ DagFive.cardWord (fg 51) := by decide
    exact ne (DagFive.cardWord_iso h)

#print axioms collision_cases
#print axioms pair39
#print axioms pair45

end DagFourExact
