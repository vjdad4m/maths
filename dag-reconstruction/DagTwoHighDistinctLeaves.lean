import DagTwoHighCards

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagLeafTails DagRepeatedPair DagTwoBitHistogram DagTwoHigh
open private outs outs_card from DagLeafTails

namespace DagTwoHigh
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem unique_two_iso {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : FIso G (univ.erase p) H (univ.erase q))
    (a : (univ.erase p : Finset (Fin (n+1))))
    (ha : erasedDeg G p a=2)
    (b : Fin (n+1)) (hb : ∀v,erasedDeg H q v=2 → v=b) :
    (e.val a).val=b := by
  let e' : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨e.val,fun u v=>e.property v u⟩
  exact hb _ ((indeg_iso e' a).symm.trans ha)

theorem separate_distinct_leaves {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : PairTwo G) (U : PairTwo H) (sep : Separate T) {p : Fin (n+1)}
    (ap : G T.a p=false) (bp : G T.b p=true) (lp : leafCount G p≠1) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) d gl
  have ht := noTwoStep_deck (by omega : 3≤n) d gt
  have sepU := separate_transfer hn d gl gt (U:=U) sep
  have pr : p∉tails G := (mem_sdiff.mp (edge_recv gt bp)).2
  obtain ⟨π,hπ⟩ := d
  let q := π p
  obtain ⟨σ,hσ⟩ := hπ p
  let e : FIso G (univ.erase p) H (univ.erase q) := cardIso σ hσ
  have es := erase_signature_eq hn ⟨π,hπ⟩ e
  rw [signature_receiver gl pr] at es
  have qr : q∉tails H := by
    intro t
    have eq := congrFun (es.trans (signature_tail ht t)) 0
    have z : (0 : Fin (n+1)).val+1≤outdeg H q := by
      have dd := tail_mem.mp t
      change 1≤outdeg H q
      omega
    exact lp (eq.trans (if_pos z))
  rw [signature_receiver hl qr] at es
  have e2 := congrFun es 1
  rw [code_high (by omega) T,code_high (by omega) U] at e2
  have one : highCount U q=1 := by simpa [highCount,ap,bp,bit] using e2.symm
  have w : ∃U' : PairTwo H,Separate U' ∧ H U'.a q=false ∧ H U'.b q=true := by
    cases ua : H U.a q <;> cases ub : H U.b q
    · simp [highCount,ua,ub,bit] at one
    · exact ⟨U,sepU,ua,ub⟩
    · exact ⟨flip U,sepU.flip,ub,ua⟩
    · simp [highCount,ua,ub,bit] at one
  obtain ⟨V,vs,va,vb⟩ := w
  obtain ⟨pa,da,_⟩ := degree2_unique_after_delete ap bp gl gt
  obtain ⟨_,_,uq⟩ := degree2_unique_after_delete va vb hl ht
  let a : (univ.erase p : Finset (Fin (n+1))) := ⟨T.a,mem_erase.mpr ⟨pa.symm,mem_univ _⟩⟩
  have match_a := unique_two_iso e a da V.a uq
  apply first_bit_suffices hn ⟨π,hπ⟩ gl gt T V
  intro k
  change highHistogram (G:=G) T.a k=highHistogram (G:=H) V.a k
  rw [←histogram_stable gl gt sep ap pr k,←histogram_stable hl ht vs va qr k]
  have hh := erasedHistogram_iso e a k
  rw [match_a] at hh
  exact hh

#print axioms separate_distinct_leaves
end DagTwoHigh
