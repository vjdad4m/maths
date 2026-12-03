import DagSeparatedSink

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagLeafTails
open DagSeparatedSink

namespace DagSeparatedSinkCorollaries
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem outdeg_iso {G H : Graph n} {e : Equiv.Perm (Fin n)}
    (h : ∀ i j,G i j=H (e i) (e j)) (v : Fin n) :
    outdeg G v=outdeg H (e v) := by
  let σ : (univ : Finset (Fin n)) ≃ (univ : Finset (Fin n)) :=
    ⟨fun i=>⟨e i,mem_univ _⟩,fun j=>⟨e.symm j,mem_univ _⟩,
      fun i=>Subtype.ext (e.symm_apply_apply _),fun j=>Subtype.ext (e.apply_symm_apply _)⟩
  let E : FIso (transpose G) univ (transpose H) univ :=
    ⟨σ,fun i j=>h j i⟩
  exact indeg_iso E ⟨v,mem_univ _⟩

theorem separated_iso {G H : Graph n} (iso : Iso G H) {p : Fin n}
    (h : SeparatedSink G p) : ∃ q,SeparatedSink H q := by
  obtain ⟨σ,hm⟩ := iso
  refine ⟨σ p,⟨?_,?_⟩⟩
  · exact (recv_iff (σ p)).mpr ((outdeg_iso hm p).symm.trans ((recv_iff p).mp h.1))
  · intro a b ae bf
    have ea := hm (σ.symm a) p
    have eb := hm (σ.symm b) p
    rw [Equiv.apply_symm_apply,ae] at ea
    rw [Equiv.apply_symm_apply,bf] at eb
    have pa := outdeg_iso hm (σ.symm a)
    have pb := outdeg_iso hm (σ.symm b)
    rw [Equiv.apply_symm_apply] at pa pb
    intro g
    exact h.2 _ _ ea eb (by omega)

private theorem no39 : ¬∃ p,SeparatedSink (DagFourExact.fg 39) p := by
  unfold SeparatedSink
  decide +kernel
private theorem no45 : ¬∃ p,SeparatedSink (DagFourExact.fg 45) p := by
  unfold SeparatedSink
  decide +kernel
private theorem no51 : ¬∃ p,SeparatedSink (DagFourExact.fg 51) p := by
  unfold SeparatedSink
  decide +kernel
private theorem no53 : ¬∃ p,SeparatedSink (DagFourExact.fg 53) p := by
  unfold SeparatedSink
  decide +kernel

theorem reconstruct_dag {G H : Graph (n+1)} (hn : 3≤n) (hd : SameDeck G H)
    (wf : WellFounded (fun a b=>G a b=true)) {p : Fin (n+1)}
    (sep : SeparatedSink G p) : Iso G H := by
  by_cases small : n=3
  · subst n
    rcases DagFourExact.collision_cases hd wf with eq|bad
    · exact eq
    · rcases bad with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
      · exact (no39 (separated_iso a sep)).elim
      · exact (no53 (separated_iso a sep)).elim
      · exact (no45 (separated_iso a sep)).elim
      · exact (no51 (separated_iso a sep)).elim
  · exact DagSeparatedSink.reconstruct (by omega) hd
      (fun x=>Bool.eq_false_iff.mpr (fun hx=>wf.irrefl.irrefl x hx)) sep

private theorem some_sink {G : Graph (n+1)} (wf : WellFounded (fun a b=>G a b=true)) :
    ∃ p : Fin (n+1),p∈Recv G := by
  obtain ⟨σ,f⟩ := topological_numbering G wf
  refine ⟨σ (Fin.last n),(recv_iff _).mpr ?_⟩
  apply indeg_zero_iff.mpr
  intro v _ _
  apply Bool.eq_false_iff.mpr
  intro e
  have e' : (rename G σ) (Fin.last n) (σ.symm v)=true := by
    simpa [rename,transpose] using e
  have absurd := f (Fin.last n) (σ.symm v) e'
  have lim := (σ.symm v).isLt
  change n<(σ.symm v).val at absurd
  omega

theorem gap_reconstruction {G H : Graph (n+1)} (hn : 3≤n) (hd : SameDeck G H)
    (wf : WellFounded (fun a b=>G a b=true))
    (gap : ∀ v w,outdeg G v+1≠outdeg G w) : Iso G H := by
  obtain ⟨p,pr⟩ := some_sink wf
  exact reconstruct_dag hn hd wf ⟨pr,fun a b _ _=>gap b a⟩

theorem even_outdegree_reconstruction {G H : Graph (n+1)} (hn : 3≤n) (hd : SameDeck G H)
    (wf : WellFounded (fun a b=>G a b=true)) (e : ∀ v,Even (outdeg G v)) :
    Iso G H := by
  apply gap_reconstruction hn hd wf
  intro v w h
  obtain ⟨i,t⟩ := e v
  obtain ⟨j,s⟩ := e w
  omega

#print axioms reconstruct_dag
#print axioms even_outdegree_reconstruction
end DagSeparatedSinkCorollaries
