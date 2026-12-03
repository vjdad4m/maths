import DagBiSeparated
import DagSeparatedSinkCorollaries

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagBiSeparated
open private outdeg_iso from DagSeparatedSinkCorollaries

namespace DagBiSeparatedCorollaries
set_option maxHeartbeats 10000000

private theorem safe_map {G H : Graph n} {σ : Equiv.Perm (Fin n)}
    (e : ∀ a b,G a b=H (σ a) (σ b)) {p : Fin n} (h : SafeIncoming G p) :
    SafeIncoming H (σ p) := by
  intro a b ac bc eq
  have ac' := e (σ.symm a) p
  have bc' := e (σ.symm b) p
  rw [Equiv.apply_symm_apply,ac] at ac'
  rw [Equiv.apply_symm_apply,bc] at bc'
  have u := outdeg_iso e (σ.symm a)
  have v := outdeg_iso e (σ.symm b)
  rw [Equiv.apply_symm_apply] at u v
  exact h _ _ ac' bc' (by omega)

private theorem sep_map {G H : Graph n} (iso : Iso G H) {p : Fin n} (h : SafeBoth G p) :
    ∃ q,SafeBoth H q := by
  obtain ⟨σ,e⟩ := iso
  exact ⟨σ p,safe_map e h.1,safe_map (G:=transpose G) (H:=transpose H) (fun a b=>e b a) h.2⟩

private theorem no39 : ¬∃ p,SafeBoth (DagFourExact.fg 39) p := by
  unfold SafeBoth SafeIncoming
  decide +kernel
private theorem no45 : ¬∃ p,SafeBoth (DagFourExact.fg 45) p := by
  unfold SafeBoth SafeIncoming
  decide +kernel
private theorem no51 : ¬∃ p,SafeBoth (DagFourExact.fg 51) p := by
  unfold SafeBoth SafeIncoming
  decide +kernel
private theorem no53 : ¬∃ p,SafeBoth (DagFourExact.fg 53) p := by
  unfold SafeBoth SafeIncoming
  decide +kernel

theorem reconstruct_dag {G H : Graph (n+1)} (hn : 3≤n) (deck : SameDeck G H)
    (wf : WellFounded (fun a b=>G a b=true)) {p : Fin (n+1)}
    (h : SafeBoth G p) : Iso G H := by
  by_cases four : n=3
  · subst n
    rcases DagFourExact.collision_cases deck wf with eq|bad
    · exact eq
    · rcases bad with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
      · exact (no39 (sep_map a h)).elim
      · exact (no53 (sep_map a h)).elim
      · exact (no45 (sep_map a h)).elim
      · exact (no51 (sep_map a h)).elim
  · exact DagBiSeparated.reconstruct (by omega) deck
      (fun x=>Bool.eq_false_iff.mpr (fun e=>wf.irrefl.irrefl x e)) h

theorem reconstruct_gaps {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) (o : ∀ a b,outdeg G a+1≠outdeg G b)
    (i : ∀ a b,indeg G univ a+1≠indeg G univ b) : Iso G H :=
  DagBiSeparated.reconstruct hn deck gl (p:=0) ⟨fun a b _ _=>o b a,fun a b _ _=>i b a⟩

theorem biregular {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) {a b : ℕ}
    (out : ∀ v,outdeg G v=a) (inc : ∀ v,indeg G univ v=b) : Iso G H := by
  apply reconstruct_gaps hn deck gl
  · simp [out]
  · simp [inc]

#print axioms reconstruct_dag
#print axioms reconstruct_gaps
end DagBiSeparatedCorollaries
