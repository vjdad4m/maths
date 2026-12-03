import DagTwoHighBase

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagLeafTails DagRepeatedPair DagTwoBitHistogram DagTwoHigh
open private erase_outdeg_eq full_degreeSet_eq from DagDegreeSignatures
open private outs outs_card from DagLeafTails

namespace DagTwoHigh
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Separate {G : Graph n} (T : PairTwo G) : Prop :=
  ∀ r,G T.a r=true → G T.b r=false

theorem Separate.flip {G : Graph n} {T : PairTwo G} (h : Separate T) : Separate (flip T) := by
  intro r b
  change G T.a r=false
  exact Bool.eq_false_iff.mpr fun a=>Bool.false_ne_true ((h r a).symm.trans b)

theorem high_ne_two {G : Graph n} {T : PairTwo G} (h : Separate T) (r : Fin n) :
    highCount T r≠2 := by
  unfold highCount
  have hh := h r
  cases aa : G T.a r <;> cases bb : G T.b r <;> simp_all [bit]

theorem separate_transfer {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    {T : PairTwo G} {U : PairTwo H} (sep : Separate T) : Separate U := by
  obtain ⟨e,ce⟩ := receiver_equiv hn d gl gt
  have ht := noTwoStep_deck (by omega : 3≤n) d gt
  intro p a
  apply Bool.eq_false_iff.mpr
  intro b
  let r : Recv H := ⟨p,edge_recv ht a⟩
  have z : highCount U r.val=highCount T (e.symm r).val := by
    have h := congrFun (ce (e.symm r)) 1
    rw [e.apply_symm_apply] at h
    rw [code_high (by omega) U,code_high (by omega) T] at h
    exact h
  have c : highCount U r.val=2 := by simp [highCount,r,a,b,bit]
  exact high_ne_two sep _ (z.symm.trans c)

def erasedDeg {n : ℕ} (G : Graph n) (p u : Fin n) : ℕ :=
  indeg (transpose G) (univ.erase p) u

theorem erasedDeg_spec {G : Graph n} (p u : Fin n) :
    erasedDeg G p u = outdeg G u-(if p≠u ∧ G u p=true then 1 else 0) :=
  erase_outdeg_eq u p

theorem degree2_unique_after_delete {G : Graph n} {T : PairTwo G} {p : Fin n}
    (ap : G T.a p=false) (bp : G T.b p=true) (gl : Loopless G) (gt : NoTwoStep G) :
    p≠T.a ∧ erasedDeg G p T.a=2 ∧ ∀ u,erasedDeg G p u=2 → u=T.a := by
  have bn : p≠T.b := fun e=>Bool.false_ne_true ((gl T.b).symm.trans (e ▸ bp))
  have z : erasedDeg G p T.a=2 := by rw [erasedDeg_spec,T.da]; simp [ap]
  refine ⟨?_,z,?_⟩
  · intro e
    have ta : T.a∈tails G := tail_mem.mpr (by rw [T.da]; decide)
    exact Bool.false_ne_true ((no_incoming_to_tail gt ta T.b).symm.trans (e ▸ bp))
  · intro u du
    have oe : outdeg G u=2 := by
      have b := T.bound u
      rw [erasedDeg_spec] at du
      split at du <;> omega
    obtain e|e := T.only u oe
    · exact e
    · subst u
      rw [erasedDeg_spec,T.db,if_pos ⟨bn,bp⟩] at du
      omega


theorem erase_signature_eq {G H : Graph (n+1)} (hn : 4≤n) (d : SameDeck G H)
    {p q : Fin (n+1)} (e : FIso G (univ.erase p) H (univ.erase q)) :
    degreeSignature G p=degreeSignature H q := by
  funext j
  unfold degreeSignature
  rw [full_degreeSet_eq hn d,degreeSet_iso e]

def cardLeaves {n : ℕ} (G : Graph n) (p r : Fin n) : ℕ :=
  ((univ.erase p).filter (fun u=>G u r=true ∧ erasedDeg G p u=1)).card

theorem cardLeaves_iso {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : FIso G (univ.erase p) H (univ.erase q)) (r : (univ.erase p : Finset (Fin (n+1)))) :
    cardLeaves G p r=cardLeaves H q (e.val r) := by
  let e' : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨e.val,fun a b=>e.property b a⟩
  unfold cardLeaves
  apply card_filter_iso e.val
  intro u
  rw [e.property u r]
  have h : erasedDeg G p u=erasedDeg H q (e.val u) := indeg_iso e' u
  rw [h]

theorem cardLeaves_stable {G : Graph (n+1)} {T : PairTwo G} {p r : Fin (n+1)}
    (gl : Loopless G) (gt : NoTwoStep G) (sep : Separate T) (ap : G T.a p=false)
    (pr : p∉tails G) (ar : G T.a r=true) :
    cardLeaves G p r=leafCount G r := by
  have nn : r≠p := by
    intro e
    rw [e,ap] at ar
    contradiction
  unfold cardLeaves leafCount headCode
  congr 1
  ext u
  by_cases ur : G u r=true
  · have up : u≠p := fun eq=>pr (eq ▸ edge_tail gl ur)
    have ed : G u p=false := by
      by_cases two : outdeg G u=2
      · obtain e|e := T.only u two
        · exact e.symm ▸ ap
        · have h : G T.b r=false := sep r ar
          rw [e,h] at ur
          contradiction
      · have one : outdeg G u=1 := by
          have m := T.bound u
          have o := tail_mem.mp (edge_tail gl ur)
          omega
        apply Bool.eq_false_iff.mpr
        intro ep
        exact nn (((target_property gl gt u one r).mp ur).trans
          ((target_property gl gt u one p).mp ep).symm)
    have ee : erasedDeg G p u=outdeg G u := by rw [erasedDeg_spec]; simp [ed]
    simp [ur,up,ee]
  · simp [ur]

def highHistogram {G : Graph (n+1)} (a : Fin (n+1)) (k : ℕ) : ℕ :=
  (univ.filter (fun r : Recv G=>leafCount G r.val=k ∧ G a r.val=true)).card

def erasedHistogram {G : Graph (n+1)} (p a : Fin (n+1)) (k : ℕ) : ℕ :=
  ((univ.erase p).filter (fun r=>cardLeaves G p r=k ∧ G a r=true)).card

theorem histogram_stable {G : Graph (n+1)} {T : PairTwo G} {p : Fin (n+1)}
    (gl : Loopless G) (gt : NoTwoStep G) (sep : Separate T) (ap : G T.a p=false)
    (pr : p∉tails G) (k : ℕ) : erasedHistogram (G:=G) p T.a k=highHistogram (G:=G) T.a k := by
  unfold erasedHistogram highHistogram
  refine Finset.card_bij' (fun r h => ⟨r,edge_recv gt (mem_filter.mp h).2.2⟩) (fun r _=>r.val) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl)
  · intro r hr
    have e := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ (⟨r,edge_recv gt e.2⟩ : Recv G),(cardLeaves_stable gl gt sep ap pr e.2 ▸ e)⟩
  · intro r hr
    have e := (mem_filter.mp hr).2
    have ne : r.val≠p := by
      intro eq
      rw [eq,ap] at e
      exact Bool.false_ne_true e.2
    rw [mem_filter]; exact ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,(cardLeaves_stable gl gt sep ap pr e.2).symm ▸ e⟩

theorem erasedHistogram_iso {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : FIso G (univ.erase p) H (univ.erase q)) (a : (univ.erase p : Finset (Fin (n+1)))) (k : ℕ) :
    erasedHistogram (G:=G) p a k=erasedHistogram (G:=H) q (e.val a) k := by
  unfold erasedHistogram
  apply card_filter_iso e.val
  intro r
  rw [cardLeaves_iso e r,e.property a r]

end DagTwoHigh
