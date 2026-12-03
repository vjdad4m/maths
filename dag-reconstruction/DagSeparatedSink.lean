import DagDegreeSignatures
import DagLeafTails

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures DagLeafTails
open private full_degreeSet_eq erase_outdeg_eq from DagDegreeSignatures

namespace DagSeparatedSink
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- Deleting a sink must not lower an adjacent vertex into the full-graph
outdegree class of a vertex not pointing to that sink. -/
def SeparatedSink (G : Graph n) (p : Fin n) : Prop :=
  p∈Recv G ∧ ∀ a b,G a p=true → G b p=false → outdeg G b+1≠outdeg G a

private theorem signature_matched {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) {p q : Fin (n+1)}
    (cardEq : Iso (DagPathSquare.card G p) (DagPathSquare.card H q)) :
    degreeSignature G p=degreeSignature H q := by
  obtain ⟨σ,hs⟩ := cardEq
  funext j
  unfold degreeSignature
  rw [full_degreeSet_eq hn deck,degreeSet_iso (cardIso σ hs)]

private theorem removed_emitter_detected {G : Graph n} {q : Fin n} (h : q∈tails G)
    (j : Fin n) (j0 : j.val=0) : 0<degreeSignature G q j := by
  let D := degreeSet G univ 1
  let U := degreeSet G (univ.erase q) 1
  have sub : U⊆D.erase q := by
    intro v ev
    obtain ⟨m,deg⟩ := mem_filter.mp ev
    change 1≤indeg (transpose G) (univ.erase q) v at deg
    rw [erase_outdeg_eq] at deg
    exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_filter.mpr ⟨mem_univ _,deg.trans (Nat.sub_le _ _)⟩⟩
  have qm : q∈D := mem_filter.mpr ⟨mem_univ _,tail_mem.mp h⟩
  have u := card_le_card sub
  rw [card_erase_of_mem qm] at u
  have d := card_pos.mpr ⟨q,qm⟩
  unfold degreeSignature
  rw [j0,zero_add]
  change 0<D.card-U.card
  omega

private theorem head_first_zero {G : Graph n} (gl : Loopless G) (p : Fin n)
    (sep : SeparatedSink G p) (j : Fin n) (j0 : j.val=0) : headCode G p j=0 := by
  unfold headCode
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  have cc := sep.2 v p a (gl p)
  have z := (recv_iff p).mp sep.1
  omega

private theorem no_low_at {G : Graph n} {p : Fin n} (j : Fin n) (j0 : j.val=0)
    (h : headCode G p j=0) {v : Fin n} (a : G v p=true) : outdeg G v≠1 := by
  intro d
  have b : v∈univ.filter (fun w=>G w p=true ∧ outdeg G w=j.val+1) :=
    mem_filter.mpr ⟨mem_univ _,a,by omega⟩
  have card := card_pos.mpr ⟨v,b⟩
  change 0<headCode G p j at card
  omega

private def yesSet (G : Graph n) (p : Fin n) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun v=>G v p=true ∧ outdeg G v=k)
private def noSet (G : Graph n) (p : Fin n) (k : ℕ) : Finset (Fin n) :=
  univ.filter (fun v=>G v p=false ∧ outdeg G v=k)

private theorem class_sum (G : Graph n) (p : Fin n) (k : ℕ) :
    (yesSet G p k).card+(noSet G p k).card=profile (transpose G) univ k := by
  have apart : Disjoint (yesSet G p k) (noSet G p k) := by
    refine disjoint_left.mpr ?_
    intro v y n
    exact Bool.false_ne_true ((mem_filter.mp n).2.1.symm.trans (mem_filter.mp y).2.1)
  have e : yesSet G p k ∪ noSet G p k=univ.filter (fun x=>outdeg G x=k) := by
    ext v
    cases h : G v p <;> simp [yesSet,noSet,h]
  rw [←card_union_of_disjoint apart,e]
  rfl

private theorem yes_counts {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : headCode G p=headCode H q) {k : ℕ} (lo : 0<k) (hi : k≤n) :
    (yesSet G p k).card=(yesSet H q k).card := by
  let j : Fin (n+1) := ⟨k-1,by omega⟩
  have jE : j.val+1=k := by dsimp [j]; omega
  have h := congrFun e j
  unfold headCode at h
  rw [jE] at h
  exact h

private theorem no_counts {G H : Graph (n+1)} {p q : Fin (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (e : headCode G p=headCode H q)
    {k : ℕ} (lo : 0<k) (hi : k≤n) :
    (noSet G p k).card=(noSet H q k).card := by
  have h := class_sum G p k
  rw [reconstruct_indeg_profile hn (transpose_deck deck),yes_counts e lo hi,←class_sum H q k] at h
  omega

private theorem edges_to_sinks {G H : Graph (n+1)} {p q a b : Fin (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (hl : Loopless H)
    (sep : SeparatedSink G p) (sig : headCode G p=headCode H q)
    (apartG : a≠p) (apartH : b≠q)
    (d : indeg (transpose G) (univ.erase p) a =
      indeg (transpose H) (univ.erase q) b) : G a p=H b q := by
  let j : Fin (n+1) := ⟨0,by omega⟩
  have z := head_first_zero gl p sep j rfl
  have zH : headCode H q j=0 := (congrFun sig j).symm.trans z
  rw [erase_outdeg_eq,erase_outdeg_eq] at d
  have capG : outdeg G a≤n := indeg_le (transpose G) a
  have capH : outdeg H b≤n := indeg_le (transpose H) b
  cases ga : G a p <;> cases hb : H b q
  · rfl
  · have g := tail_mem.mp (edge_tail hl hb)
    have g' := no_low_at j rfl zH hb
    have deg : outdeg G a+1=outdeg H b := by simp [ga,hb,apartG.symm,apartH.symm] at d; omega
    have pos : 0<(yesSet H q (outdeg H b)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb,rfl⟩⟩
    rw [←yes_counts sig g capH] at pos
    obtain ⟨x,xp⟩ := card_pos.mp pos
    have ex := (mem_filter.mp xp).2
    exact (sep.2 x a ex.1 ga (deg.trans ex.2.symm)).elim
  · have g := tail_mem.mp (edge_tail gl ga)
    have g' := no_low_at j rfl z ga
    have deg : outdeg H b+1=outdeg G a := by simp [ga,hb,apartG.symm,apartH.symm] at d; omega
    have pb : 0<outdeg H b := by omega
    have pos : 0<(noSet H q (outdeg H b)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb,rfl⟩⟩
    rw [←no_counts hn deck sig pb capH] at pos
    obtain ⟨x,xp⟩ := card_pos.mp pos
    have ex := (mem_filter.mp xp).2
    exact (sep.2 a x ga ex.1 (by omega)).elim
  · rfl

theorem reconstruct {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) {p : Fin (n+1)} (sep : SeparatedSink G p) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  obtain ⟨π,mate⟩ := deck
  let q := π p
  have same := signature_matched hn ⟨π,mate⟩ (mate p)
  have sG := signature_receiver gl (mem_sdiff.mp sep.1).2
  let j : Fin (n+1) := ⟨0,by omega⟩
  have z := head_first_zero gl p sep j rfl
  have no : q∉tails H := by
    intro e
    have wt := removed_emitter_detected e j rfl
    rw [←same,sG,z] at wt
    contradiction
  have sH := signature_receiver hl no
  rw [sG,sH] at same
  obtain ⟨σ,hσ⟩ := mate p
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (i : Fin n) : τ (p.succAbove i)=q.succAbove (σ i) := by simp [τ]
  have outG (v : Fin (n+1)) : G p v=false :=
    Bool.eq_false_iff.mpr (fun e=>(mem_sdiff.mp sep.1).2 (edge_tail gl e))
  have outH (v : Fin (n+1)) : H q v=false :=
    Bool.eq_false_iff.mpr (fun e=>no (edge_tail hl e))
  have eq_to (i : Fin n) : G (p.succAbove i) p=H (q.succAbove (σ i)) q := by
    let E : FIso G (univ.erase p) H (univ.erase q) := cardIso σ hσ
    let flip : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
      ⟨E.val,fun a b=>E.property b a⟩
    have d := indeg_iso flip (eraseEquiv p i)
    have eq : indeg (transpose G) (univ.erase p) (p.succAbove i) =
        indeg (transpose H) (univ.erase q) (q.succAbove (σ i)) := by
      simpa [flip,E,cardIso] using d
    exact edges_to_sinks hn ⟨π,mate⟩ gl hl sep same
      (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) eq
  refine ⟨τ,?_⟩
  intro a b
  by_cases ap : a=p
  · subst a
    rw [h₀,outG,outH]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ap
    by_cases bp : b=p
    · subst b
      rw [h₀,hs]
      exact eq_to i
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq bp
      rw [hs,hs]
      exact hσ i j

theorem reconstruct_source {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) {p : Fin (n+1)} (sep : SeparatedSink (transpose G) p) : Iso G H :=
  transpose_iso (reconstruct hn (transpose_deck deck) gl sep)

#print axioms reconstruct
#print axioms reconstruct_source
end DagSeparatedSink
