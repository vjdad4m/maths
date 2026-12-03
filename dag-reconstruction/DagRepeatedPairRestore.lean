import DagRepeatedPair

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagLeafTails DagRepeatedPair
open private high_iff low_iff recv_color_iff from DagLeafTails
open private same_slot dup_transfer from DagRepeatedPair
open scoped BigOperators

namespace DagRepeatedPairRestore
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private theorem presence {G : Graph n} {d : ℕ} (T : Duplicate G d)
    {a b : Fin n} (lo : 1<outdeg G a) (ne : outdeg G a≠d) {j : Fin n}
    (jE : outdeg G a=j.val+1) : 0<headCode G b j ↔ G a b=true := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have y := (mem_filter.mp hx).2
    have eq := T.others a x lo ne (jE.trans y.2.symm)
    exact eq.symm ▸ y.1
  · intro e
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e,jE⟩⟩

private theorem ordered_colors {G H : Graph (n+1)} {d : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (hl : Loopless H) (ht : NoTwoStep H) (T : Duplicate G d) (U : Duplicate H d)
    (e : Recv G≃Recv H) (eh : ∀ v,headCode H (e v).val=headCode G v.val) :
    ∃ σ : Equiv.Perm (Fin (n+1)),
      (∀ v,colorFrom hl ht (Equiv.refl (Recv H)) (σ v)=colorFrom gl gt e v) ∧
      σ T.a=U.a ∧ σ T.b=U.b := by
  classical
  let gc := colorFrom gl gt e
  let hc := colorFrom hl ht (Equiv.refl (Recv H))
  obtain ⟨ρ,hρ⟩ := colorEquiv gc hc (color_sizes hn deck gl gt hl ht e eh)
  have da : gc T.a=Sum.inl d := (high_iff gl gt e _ _).mpr ⟨T.hi,T.da⟩
  have db : gc T.b=Sum.inl d := (high_iff gl gt e _ _).mpr ⟨T.hi,T.db⟩
  have qa := (high_iff hl ht (Equiv.refl (Recv H)) _ _).mp ((hρ T.a).trans da)
  have qb := (high_iff hl ht (Equiv.refl (Recv H)) _ _).mp ((hρ T.b).trans db)
  have ab : ρ T.a≠ρ T.b := fun h=>T.ab (ρ.injective h)
  rcases U.only _ qa.2 with ha|ha <;> rcases U.only _ qb.2 with hb|hb
  · exact (ab (ha.trans hb.symm)).elim
  · exact ⟨ρ,hρ,ha,hb⟩
  · let sw := Equiv.swap U.a U.b
    have ca : hc U.a=Sum.inl d := (high_iff hl ht (Equiv.refl (Recv H)) _ _).mpr ⟨U.hi,U.da⟩
    have cb : hc U.b=Sum.inl d := (high_iff hl ht (Equiv.refl (Recv H)) _ _).mpr ⟨U.hi,U.db⟩
    have keep (v : Fin (n+1)) : hc (sw v)=hc v := by
      by_cases ae : v=U.a
      · subst v; simp [sw,ca,cb]
      · by_cases be : v=U.b
        · subst v; simp [sw,ca,cb]
        · rw [Equiv.swap_apply_of_ne_of_ne ae be]
    refine ⟨ρ.trans sw,fun v=>(keep _).trans (hρ v),?_,?_⟩
    · simp [Equiv.trans_apply,ha,sw]
    · simp [Equiv.trans_apply,hb,sw]
  · exact (ab (ha.trans hb.symm)).elim

theorem from_refined {G H : Graph (n+1)} {d : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (hl : Loopless H) (ht : NoTwoStep H) (T : Duplicate G d) (U : Duplicate H d)
    (e : Recv G≃Recv H) (eh : ∀ v,
      headCode H (e v).val=headCode G v.val ∧
      H U.a (e v).val=G T.a v.val ∧ H U.b (e v).val=G T.b v.val) :
    Iso G H := by
  obtain ⟨σ,hσ,aa,bb⟩ := ordered_colors hn deck gl gt hl ht T U e (fun v=>(eh v).1)
  let gc := colorFrom gl gt e
  let hc := colorFrom hl ht (Equiv.refl (Recv H))
  have recv_match (r : Recv G) : σ r.val=(e r).val := by
    have eq : gc r.val=Sum.inr (Sum.inr (e r)) := by simp [gc,colorFrom,r.prop]
    exact (recv_color_iff hl ht (Equiv.refl (Recv H)) _ _).mp ((hσ _).trans eq)
  have recv_back {v : Fin (n+1)} (h : σ v∈Recv H) : v∈Recv G := by
    let r : Recv H := ⟨σ v,h⟩
    have z := recv_match (e.symm r)
    rw [e.apply_symm_apply] at z
    have q : (e.symm r).val=v := σ.injective z
    exact q ▸ (e.symm r).prop
  refine ⟨σ,fun a b=>?_⟩
  by_cases ar : a∈Recv G
  · have ae := recv_match (⟨a,ar⟩ : Recv G)
    have rr : σ a∈Recv H := by rw [ae]; exact (e ⟨a,ar⟩).prop
    exact (Bool.eq_false_iff.mpr (fun edge=>(mem_sdiff.mp ar).2 (edge_tail gl edge))).trans
      (Bool.eq_false_iff.mpr (fun edge=>(mem_sdiff.mp rr).2 (edge_tail hl edge))).symm
  · by_cases br : b∈Recv G
    · let v : Recv G := ⟨b,br⟩
      have be := recv_match v
      change σ b=(e v).val at be
      rw [be]
      by_cases lo : outdeg G a=1
      · let r := e (target gl gt a lo)
        have co : gc a=Sum.inr (Sum.inl r) := by simp [gc,colorFrom,ar,lo,r]
        have z := (low_iff hl ht (Equiv.refl (Recv H)) (σ a) r).mp ((hσ _).trans co)
        have eq : G a b=true ↔ H (σ a) (e v).val=true := by
          constructor
          · intro h
            have q := (low_iff gl gt e a (e v)).mpr ⟨lo,by simpa [v] using h⟩
            exact (low_iff hl ht (Equiv.refl (Recv H)) _ _).mp ((hσ _).trans q) |>.2
          · intro h
            have q := (low_iff hl ht (Equiv.refl (Recv H)) (σ a) (e v)).mpr ⟨z.1,h⟩
            simpa [v] using ((low_iff gl gt e _ _).mp ((hσ _).symm.trans q)).2
        cases ga : G a b <;> cases hb : H (σ a) (e v).val <;> simp_all
      · have p := tail_mem.mp (not_recv_tail ar)
        have hi : 1<outdeg G a := by omega
        have co : gc a=Sum.inl (outdeg G a) := (high_iff gl gt e _ _).mpr ⟨hi,rfl⟩
        have deg := ((high_iff hl ht (Equiv.refl (Recv H)) _ _).mp ((hσ _).trans co)).2
        by_cases same : outdeg G a=d
        · obtain rfl|rfl := T.only _ same
          · exact (eh v).2.1.symm.trans (congrArg (fun x=>H x (e v).val) aa).symm
          · exact (eh v).2.2.symm.trans (congrArg (fun x=>H x (e v).val) bb).symm
        · have bound : outdeg G a≤n := indeg_le (transpose G) a
          let j : Fin (n+1) := ⟨outdeg G a-1,by omega⟩
          have je : outdeg G a=j.val+1 := by dsimp [j]; omega
          have hh : 1<outdeg H (σ a) := by omega
          have hne : outdeg H (σ a)≠d := by omega
          have u := presence (b:=b) T hi same je
          have w := presence (b:=(e v).val) U hh hne (deg.trans je)
          rw [show headCode H (e v).val j=headCode G b j from congrFun (eh v).1 j] at w
          have out := u.symm.trans w
          cases ga : G a b <;> cases hb : H (σ a) (e v).val <;> simp_all
    · have nhr : σ b∉Recv H := fun h=>br (recv_back h)
      rw [no_incoming_to_tail gt (not_recv_tail br),
        no_incoming_to_tail ht (not_recv_tail nhr)]

/-- A single repeated higher outdegree of multiplicity two is reconstructible
when its emitter deletion is distinguished from all receiver deletions. -/
theorem reconstruct {G H : Graph (n+1)} {d : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : Duplicate G d) (spot : CanSpot G d) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  have ht := noTwoStep_deck (by omega) deck gt
  obtain ⟨π,mate⟩ := deck
  let sameDeck : SameDeck G H := ⟨π,mate⟩
  let q := π T.b
  have qdeg := same_slot hn sameDeck gl gt hl ht T spot (mate T.b)
  obtain ⟨ρ,hρ⟩ := full_outdegree_equiv hn sameDeck
  obtain ⟨U,uq⟩ := dup_transfer T ρ hρ qdeg
  have h : Iso (card G T.b) (card H U.b) := by rw [uq]; exact mate T.b
  obtain ⟨τ,hτ⟩ := h
  obtain ⟨e,he⟩ := refined_receivers hn sameDeck gl gt ht T U (cardIso τ hτ)
  exact from_refined hn sameDeck gl gt hl ht T U e he


theorem gap_below_duplicate {G H : Graph (n+1)} {d k : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : Duplicate G d) (k0 : 0<k) (kd : k≤d) (no : ∀ v,outdeg G v≠k) :
    Iso G H := by
  have cap : d≤n := T.da ▸ indeg_le (transpose G) T.a
  exact reconstruct hn deck gl gt T (spot_if_missing k0 kd (kd.trans cap) no)

#print axioms reconstruct
#print axioms gap_below_duplicate
end DagRepeatedPairRestore
