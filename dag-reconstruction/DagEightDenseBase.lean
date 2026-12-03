import DagEightDenseRepresent
import DagRecognize
import DagSevenBase
import Mathlib.Tactic.FinCases

open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagArcCount

namespace DagEightDense
set_option maxHeartbeats 500000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

def color (G : Graph 7) (i : Fin 7) : ℕ := indeg G univ i+8*outdeg G i

def localScore (G : Graph 7) : ℕ :=
  ((∑ i, DagSeven.score (color G i))+
    ∑ i,∑ j, if G i j then DagSeven.score (64+64*color G i+color G j) else 0)%DagSeven.modulus

def key (G : Graph 8) : ℕ :=
  (∑ p, DagSeven.score (localScore (card G p)))%DagSeven.modulus

private theorem color_iso {G H : Graph 7} {σ : Equiv.Perm (Fin 7)}
    (e : ∀ i j,G i j=H (σ i) (σ j)) (v : Fin 7) : color G v=color H (σ v) := by
  let f : (univ : Finset (Fin 7)) ≃ (univ : Finset (Fin 7)) :=
    ⟨fun i=>⟨σ i,mem_univ _⟩,fun i=>⟨σ.symm i,mem_univ _⟩,
      fun i=>Subtype.ext (σ.symm_apply_apply _),fun i=>Subtype.ext (σ.apply_symm_apply _)⟩
  let a : FIso G univ H univ := ⟨f,fun i j=>e i j⟩
  let b : FIso (transpose G) univ (transpose H) univ := ⟨f,fun i j=>e j i⟩
  have l := indeg_iso a ⟨v,mem_univ _⟩
  have r := indeg_iso b ⟨v,mem_univ _⟩
  change indeg G univ v=indeg H univ (σ v) at l
  change outdeg G v=outdeg H (σ v) at r
  unfold color
  rw [l,r]

theorem localScore_iso {G H : Graph 7} (iso : Iso G H) : localScore G=localScore H := by
  obtain ⟨σ,e⟩ := iso
  have v : (∑ i,DagSeven.score (color G i))=∑ i,DagSeven.score (color H i) := by
    calc
      _ = ∑ i,DagSeven.score (color H (σ i)) :=
        sum_congr rfl (fun i _=>congrArg DagSeven.score (color_iso e i))
      _ = _ := Equiv.sum_comp σ (fun i=>DagSeven.score (color H i))
  have a : (∑ i,∑ j,if G i j then DagSeven.score (64+64*color G i+color G j) else 0)=
    ∑ i,∑ j,if H i j then DagSeven.score (64+64*color H i+color H j) else 0 := by
    calc
      _ = ∑ i,∑ j,if H (σ i) (σ j) then DagSeven.score (64+64*color H (σ i)+color H (σ j)) else 0 := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [e i j,color_iso e i,color_iso e j]
      _ = ∑ i,∑ j,if H (σ i) j then DagSeven.score (64+64*color H (σ i)+color H j) else 0 :=
        sum_congr rfl fun i _=>Equiv.sum_comp σ
          (fun j=>if H (σ i) j then DagSeven.score (64+64*color H (σ i)+color H j) else 0)
      _ = _ := Equiv.sum_comp σ (fun i : Fin 7=>∑ j,if H i j then DagSeven.score (64+64*color H i+color H j) else 0)
  unfold localScore
  rw [v,a]

theorem key_eq {G H : Graph 8} (deck : SameDeck G H) : key G=key H := by
  obtain ⟨σ,e⟩ := deck
  unfold key
  apply congrArg (fun z : ℕ=>z%DagSeven.modulus)
  calc
    _ = ∑ p,DagSeven.score (localScore (card H (σ p))) :=
      sum_congr rfl fun p _=>congrArg DagSeven.score (localScore_iso (e p))
    _ = _ := Equiv.sum_comp σ (fun p=>DagSeven.score (localScore (card H p)))

#print axioms key_eq
end DagEightDense
