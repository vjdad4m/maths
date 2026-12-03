import DagBiDegreeSignatures

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures DagBiDegreeSignatures DagSeparatedSink
open private erase_outdeg_eq from DagDegreeSignatures
open private signature_matched yesSet noSet yes_counts class_sum from DagSeparatedSink
open scoped BigOperators

namespace DagBiSeparated
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def SafeIncoming (G : Graph n) (p : Fin n) : Prop :=
  ∀ a b,G a p=true → G b p=false → outdeg G b+1≠outdeg G a
def SafeBoth (G : Graph n) (p : Fin n) : Prop :=
  SafeIncoming G p ∧ SafeIncoming (transpose G) p

private theorem degree_capped_at_card {G H : Graph (n+1)} {p q : Fin (n+1)}
    (gn : Loopless G) (hn : Loopless H) (h : SafeIncoming G p)
    (same : degreeSignature G p=degreeSignature H q) :
    outdeg H q≤outdeg G p := by
  have d : outdeg G p≤n := indeg_le (transpose G) p
  let j : Fin (n+1) := ⟨outdeg G p,by omega⟩
  have z : headCode G p j=0 := by
    unfold headCode
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v e
    obtain ⟨a,b⟩ := (mem_filter.mp e).2
    exact h v p a (gn p) b.symm
  have f := congrFun same j
  rw [signature_decompose gn,signature_decompose hn,z,add_zero] at f
  have zz : tailCode (outdeg G p) j=0 := by
    unfold tailCode
    change (if outdeg G p+1≤outdeg G p then (1:ℕ) else 0)=0
    simp
  rw [zz] at f
  unfold tailCode at f
  change 0=(if outdeg G p+1≤outdeg H q then 1 else 0)+headCode H q j at f
  by_contra! b
  rw [if_pos (by omega)] at f
  omega

private theorem match_degrees {G H : Graph (n+1)} {p q : Fin (n+1)}
    (gl : Loopless G) (hl : Loopless H) (h : SafeBoth G p)
    (oa : degreeSignature G p=degreeSignature H q)
    (ia : degreeSignature (transpose G) p=degreeSignature (transpose H) q) :
    outdeg G p=outdeg H q ∧ outdeg (transpose G) p=outdeg (transpose H) q := by
  have out := degree_capped_at_card gl hl h.1 oa
  have inside := degree_capped_at_card (G:=transpose G) (H:=transpose H) gl hl h.2 ia
  have eq := congrArg (fun f : Fin (n+1)→ℕ=>∑ j,f j) oa
  rw [signature_sum gl,signature_sum hl] at eq
  change outdeg G p+outdeg (transpose G) p=outdeg H q+outdeg (transpose H) q at eq
  omega

private theorem match_head {G H : Graph (n+1)} {p q : Fin (n+1)}
    (gl : Loopless G) (hl : Loopless H) (oa : degreeSignature G p=degreeSignature H q)
    (d : outdeg G p=outdeg H q) : headCode G p=headCode H q := by
  funext j
  have e := congrFun oa j
  rw [signature_decompose gl,signature_decompose hl,d] at e
  omega

private theorem yes_zero {G : Graph n} (gl : Loopless G) (p : Fin n) :
    (yesSet G p 0).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  obtain ⟨e,b⟩ := (mem_filter.mp h).2
  have a := tail_mem.mp (edge_tail gl e)
  omega

private theorem no_counts_all {G H : Graph (n+1)} {p q : Fin (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (hl : Loopless H)
    (sig : headCode G p=headCode H q) {k : ℕ} (hi : k≤n) :
    (noSet G p k).card=(noSet H q k).card := by
  have eq := class_sum G p k
  rw [reconstruct_indeg_profile hn (transpose_deck deck),←class_sum H q k] at eq
  by_cases k0 : k=0
  · subst k
    rw [yes_zero gl,yes_zero hl,zero_add,zero_add] at eq
    exact eq
  · rw [yes_counts sig (by omega) hi] at eq
    omega

private theorem incoming_same {G H : Graph (n+1)} {a b p q : Fin (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (hl : Loopless H)
    (safe : SafeIncoming G p) (sig : headCode G p=headCode H q) (ap : a≠p) (bq : b≠q)
    (dv : indeg (transpose G) (univ.erase p) a = indeg (transpose H) (univ.erase q) b) :
    G a p=H b q := by
  have capH : outdeg H b≤n := indeg_le (transpose H) b
  rw [erase_outdeg_eq,erase_outdeg_eq] at dv
  cases ga : G a p <;> cases hb : H b q
  · rfl
  · have bpos := tail_mem.mp (edge_tail hl hb)
    have deg : outdeg G a+1=outdeg H b := by simp [ga,hb,ap.symm,bq.symm] at dv; omega
    have nonempty : 0<(yesSet H q (outdeg H b)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb,rfl⟩⟩
    rw [←yes_counts sig bpos capH] at nonempty
    obtain ⟨x,hx⟩ := card_pos.mp nonempty
    have u := (mem_filter.mp hx).2
    exact (safe x a u.1 ga (deg.trans u.2.symm)).elim
  · have apos := tail_mem.mp (edge_tail gl ga)
    have deg : outdeg H b+1=outdeg G a := by simp [ga,hb,ap.symm,bq.symm] at dv; omega
    have nonempty : 0<(noSet H q (outdeg H b)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb,rfl⟩⟩
    rw [←no_counts_all hn deck gl hl sig capH] at nonempty
    obtain ⟨x,hx⟩ := card_pos.mp nonempty
    have u := (mem_filter.mp hx).2
    exact (safe a x ga u.1 (by omega)).elim
  · rfl

theorem reconstruct {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) {p : Fin (n+1)} (h : SafeBoth G p) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  obtain ⟨π,eq⟩ := deck
  let q := π p
  have deck : SameDeck G H := ⟨π,eq⟩
  have td := transpose_deck deck
  have tEq : Iso (DagPathSquare.card (transpose G) p) (DagPathSquare.card (transpose H) q) :=
    flip_card_iso p q (eq p)
  have outs := signature_matched hn deck (eq p)
  have ins := signature_matched hn td tEq
  have d := match_degrees gl hl h outs ins
  have o := match_head gl hl outs d.1
  have i := match_head (G:=transpose G) (H:=transpose H) gl hl ins d.2
  obtain ⟨σ,hσ⟩ := eq p
  let E : FIso G (univ.erase p) H (univ.erase q) := cardIso σ hσ
  let tE : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨E.val,fun x y=>E.property y x⟩
  have incoming (k : Fin n) : G (p.succAbove k) p=H (q.succAbove (σ k)) q := by
    have e := indeg_iso tE (eraseEquiv p k)
    have c : indeg (transpose G) (univ.erase p) (p.succAbove k) =
        indeg (transpose H) (univ.erase q) (q.succAbove (σ k)) := by simpa [tE,E,cardIso] using e
    exact incoming_same hn deck gl hl h.1 o (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) c
  have outgoing (k : Fin n) : G p (p.succAbove k)=H q (q.succAbove (σ k)) := by
    have e := indeg_iso E (eraseEquiv p k)
    have c : indeg G (univ.erase p) (p.succAbove k) =
        indeg H (univ.erase q) (q.succAbove (σ k)) := by simpa [E,cardIso] using e
    exact incoming_same (G:=transpose G) (H:=transpose H) hn td gl hl h.2 i
      (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) c
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (j : Fin n) : τ (p.succAbove j)=q.succAbove (σ j) := by simp [τ]
  refine ⟨τ,?_⟩
  intro a b
  by_cases a0 : a=p <;> by_cases b0 : b=p
  · subst a; subst b
    rw [h₀,gl,hl]
  · subst a
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [h₀,hs]
    exact outgoing k
  · subst b
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq a0
    rw [hs,h₀]
    exact incoming k
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq a0
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [hs,hs]
    exact hσ j k

theorem all_even {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) (oe : ∀ v,Even (outdeg G v)) (ie : ∀ v,Even (indeg G univ v)) :
    Iso G H := by
  apply reconstruct hn deck gl (p:=0)
  constructor
  · intro a b _ _ e
    obtain ⟨i,hi⟩ := oe a
    obtain ⟨j,hj⟩ := oe b
    omega
  · intro a b _ _ e
    change indeg G univ b+1=indeg G univ a at e
    obtain ⟨i,hi⟩ := ie a
    obtain ⟨j,hj⟩ := ie b
    omega

#print axioms reconstruct
#print axioms all_even
end DagBiSeparated
