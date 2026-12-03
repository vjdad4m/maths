import DagKellyConnected

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly

namespace DagKelly
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def glueEquiv {S T C D : Finset V} (cs : C⊆S) (dt : D⊆T)
    (e : C≃D) (r : (S\C : Finset V)≃(T\D : Finset V)) : S≃T := by
  let f (x : S) : T :=
    if a : x.val∈C then
      ⟨(e ⟨x.val,a⟩).val,dt (e ⟨x.val,a⟩).prop⟩
    else
      let y := r ⟨x.val,mem_sdiff.mpr ⟨x.prop,a⟩⟩
      ⟨y.val,(mem_sdiff.mp y.prop).1⟩
  let g (y : T) : S :=
    if b : y.val∈D then
      ⟨(e.symm ⟨y.val,b⟩).val,cs (e.symm ⟨y.val,b⟩).prop⟩
    else
      let x := r.symm ⟨y.val,mem_sdiff.mpr ⟨y.prop,b⟩⟩
      ⟨x.val,(mem_sdiff.mp x.prop).1⟩
  refine ⟨f,g,?_,?_⟩
  · intro x
    by_cases a : x.val∈C
    · have y := (e (⟨x.val,a⟩ : C)).prop
      apply Subtype.ext
      simp only [g,f,dif_pos a,dif_pos y]
      exact congrArg Subtype.val (e.symm_apply_apply (⟨x.val,a⟩ : C))
    · have y := (mem_sdiff.mp (r (⟨x.val,mem_sdiff.mpr ⟨x.prop,a⟩⟩ : (S\C : Finset V))).prop).2
      apply Subtype.ext
      simp only [g,f,dif_neg a,dif_neg y]
      exact congrArg Subtype.val (r.symm_apply_apply (⟨x.val,mem_sdiff.mpr ⟨x.prop,a⟩⟩ : (S\C : Finset V)))
  · intro y
    by_cases b : y.val∈D
    · have x := (e.symm (⟨y.val,b⟩ : D)).prop
      apply Subtype.ext
      simp only [g,f,dif_pos b,dif_pos x]
      exact congrArg Subtype.val (e.apply_symm_apply (⟨y.val,b⟩ : D))
    · have x := (mem_sdiff.mp (r.symm (⟨y.val,mem_sdiff.mpr ⟨y.prop,b⟩⟩ : (T\D : Finset V))).prop).2
      apply Subtype.ext
      simp only [g,f,dif_neg b,dif_neg x]
      exact congrArg Subtype.val (r.apply_symm_apply (⟨y.val,mem_sdiff.mpr ⟨y.prop,b⟩⟩ : (T\D : Finset V)))

@[simp] theorem glue_inside {S T C D : Finset V} (cs : C⊆S) (dt : D⊆T)
    (e : C≃D) (r : (S\C : Finset V)≃(T\D : Finset V)) {a : S} (ha : a.val∈C) :
    (glueEquiv cs dt e r a).val=(e ⟨a.val,ha⟩).val := by
  simp [glueEquiv,ha]

@[simp] theorem glue_outside {S T C D : Finset V} (cs : C⊆S) (dt : D⊆T)
    (e : C≃D) (r : (S\C : Finset V)≃(T\D : Finset V)) {a : S} (ha : a.val∉C) :
    (glueEquiv cs dt e r a).val=(r ⟨a.val,mem_sdiff.mpr ⟨a.prop,ha⟩⟩).val := by
  simp [glueEquiv,ha]

noncomputable def glueIso {S T C D : Finset V} {G H : V→V→Bool}
    (cs : C⊆S) (dt : D⊆T) (g : NoCross G S C) (h : NoCross H T D)
    (e : FIso G C H D) (r : FIso G (S\C) H (T\D)) : FIso G S H T := by
  refine ⟨glueEquiv cs dt e.val r.val,fun a b=>?_⟩
  by_cases ac : a.val∈C <;> by_cases bc : b.val∈C
  · rw [glue_inside _ _ _ _ ac,glue_inside _ _ _ _ bc]
    exact e.property ⟨a.val,ac⟩ ⟨b.val,bc⟩
  · rw [glue_inside _ _ _ _ ac,glue_outside _ _ _ _ bc]
    exact (g a.val ac b.val (mem_sdiff.mpr ⟨b.prop,bc⟩)).1.trans
      (h _ (e.val ⟨a.val,ac⟩).prop _ (r.val ⟨b.val,mem_sdiff.mpr ⟨b.prop,bc⟩⟩).prop).1.symm
  · rw [glue_outside _ _ _ _ ac,glue_inside _ _ _ _ bc]
    exact (g b.val bc a.val (mem_sdiff.mpr ⟨a.prop,ac⟩)).2.trans
      (h _ (e.val ⟨b.val,bc⟩).prop _ (r.val ⟨a.val,mem_sdiff.mpr ⟨a.prop,ac⟩⟩).prop).2.symm
  · rw [glue_outside _ _ _ _ ac,glue_outside _ _ _ _ bc]
    exact r.property ⟨a.val,mem_sdiff.mpr ⟨a.prop,ac⟩⟩ ⟨b.val,mem_sdiff.mpr ⟨b.prop,bc⟩⟩

theorem connected_of_copy_card {G H : V→V→Bool} {S T : Finset V}
    (e : FIso G S H T) : WeakConnected G S ↔ WeakConnected H T :=
  (copy_connected_iff (induced_copy G S)).symm.trans
    (copy_connected_iff ((copy_transfer e).mp (induced_copy G S)))

theorem maximal_connected {G : V→V→Bool} {S : Finset V} (s : S.Nonempty) :
    ∃ C, C⊆S ∧ WeakConnected G C ∧
      ∀ D⊆S,WeakConnected G D → D.card≤C.card := by
  classical
  let A := S.powerset.filter (WeakConnected G)
  obtain ⟨a,ha⟩ := s
  have n : A.Nonempty := ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),singleton_connected G a⟩⟩
  obtain ⟨C,hC,maj⟩ := exists_max_image A Finset.card n
  obtain ⟨cS,cw⟩ := mem_filter.mp hC
  exact ⟨C,mem_powerset.mp cS,cw,fun D ds w=>maj D (mem_filter.mpr ⟨mem_powerset.mpr ds,w⟩)⟩

theorem copy_of_positive {P : Graph m} {G : V→V→Bool} {S : Finset V}
    (pos : 0<occurrences P G S) : ∃ U⊆S,Copy P G U := by
  obtain ⟨U,hU⟩ := card_pos.mp pos
  exact ⟨U,(mem_copies.mp hU).1,(mem_copies.mp hU).2⟩

theorem copy_gives_positive {P : Graph m} {G : V→V→Bool} {S U : Finset V}
    (sub : U⊆S) (c : Copy P G U) : 0<occurrences P G S :=
  card_pos.mpr ⟨U,mem_copies.mpr ⟨sub,c⟩⟩

noncomputable def inducedIso {G H : V→V→Bool} {S T : Finset V}
    (d : Fin S.card≃T)
    (h : ∀ i j,inducedPattern G S i j=H (d i) (d j)) : FIso G S H T := by
  let e := indexEquiv S
  refine ⟨e.symm.trans d,fun a b=>?_⟩
  have v := h (e.symm a) (e.symm b)
  change G (e (e.symm a)) (e (e.symm b))=H (d (e.symm a)) (d (e.symm b)) at v
  simpa only [Equiv.trans_apply,e.apply_symm_apply] using v

def ConnectedCounts (G H : V→V→Bool) (S T : Finset V) : Prop :=
  ∀ (m : ℕ) (P : Graph m), (weakSimple P).Connected → occurrences P G S=occurrences P H T

/-- Equal counts of all connected induced patterns imply an isomorphism.
Peel a maximum connected induced set and its matching copy at each step. -/
theorem from_connected_counts {G H : V→V→Bool} {S T : Finset V}
    (sz : S.card=T.card) (counts : ConnectedCounts G H S T) : Nonempty (FIso G S H T) := by
  classical
  have solve (k : ℕ) (S T : Finset V) (sk : S.card=k)
      (sz : S.card=T.card) (counts : ConnectedCounts G H S T) : Nonempty (FIso G S H T) := by
    induction k using Nat.strong_induction_on generalizing S T with
    | h k ih =>
      by_cases non : S.Nonempty
      · obtain ⟨C,cs,cw,cMax⟩ := maximal_connected (G:=G) non
        let P := inducedPattern G C
        have pc : (weakSimple P).Connected := induced_pattern_connected cw
        have posG : 0<occurrences P G S := copy_gives_positive cs (induced_copy G C)
        have eq := counts C.card P pc
        obtain ⟨D,dt,cd⟩ := copy_of_positive (eq ▸ posG)
        have dw := (copy_connected_iff cd).mp pc
        have dc : D.card=C.card := copy_card cd
        have dMax (U : Finset V) (ut : U⊆T) (uw : WeakConnected H U) : U.card≤D.card := by
          let Q := inducedPattern H U
          have uq := induced_pattern_connected uw
          have cc := counts U.card Q uq
          have hp := copy_gives_positive ut (induced_copy H U)
          obtain ⟨B,bs,bp⟩ := copy_of_positive (cc.symm ▸ hp)
          have bound := cMax B bs ((copy_connected_iff bp).mp uq)
          rw [copy_card bp,←dc] at bound
          exact bound
        obtain ⟨e,he⟩ := cd
        let iso : FIso G C H D := inducedIso e he
        have sepG := noCross_maximal cs cw cMax
        have sepH := noCross_maximal dt dw dMax
        have rem : ConnectedCounts G H (S\C) (T\D) := by
          intro m R rc
          have all := counts m R rc
          rw [occurrences_split rc cs sepG,occurrences_split rc dt sepH,
            iso_occs (P:=R) iso] at all
          exact Nat.add_left_cancel all
        have cr : 0<C.card := by
          have nz := cw.nonempty
          obtain ⟨x⟩ := nz
          exact card_pos.mpr ⟨x.val,x.prop⟩
        have srem := card_sdiff_of_subset cs
        have trem := card_sdiff_of_subset dt
        have rsz : (S\C).card=(T\D).card := by omega
        have cp := card_le_card cs
        have lower : (S\C).card<k := by omega
        obtain ⟨r⟩ := ih (S\C).card lower (S\C) (T\D) rfl rsz rem
        exact ⟨glueIso cs dt sepG sepH iso r⟩
      · have se : S=∅ := not_nonempty_iff_eq_empty.mp non
        have te : T=∅ := card_eq_zero.mp (by rw [se,card_empty] at sz; exact sz.symm)
        subst S; subst T
        exact ⟨⟨Equiv.refl _,fun x _=>False.elim ((notMem_empty x.val) x.prop)⟩⟩
  exact solve S.card S T rfl sz counts

#print axioms from_connected_counts
end DagKelly
