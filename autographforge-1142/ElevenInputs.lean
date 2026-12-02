import ElevenClassLogic

/-! Every trusted input clause is checked against its graph-theoretic source. -/
namespace CubicAttachment.ElevenPort
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

def keyAtoms (c : Fin 3) (v : V) : List Atom := (major c).map (fun a=>atom a v)

private theorem before_pivot : ∀ c v,v∈major c→Inner v ∧ v.val<pivot c := by decide
private theorem free_inner : ∀ c v,Free c v→Inner v := by decide

private theorem key_of_assignment (H : SimpleGraph V) [DecidableRel H.Adj] {c : Fin 3} {v : V}
    (free : Free c v) : bitsKey ((keyAtoms c v).map (assignment H))=key H c v := by
  unfold keyAtoms key
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  have P := before_pivot c a ha
  have R : a.val<v.val := P.2.trans_le free.1
  simp [assignment,atom_pair a v P.1 (free_inner c v free) R]

def LabeledOK (c : Fin 3) (m : Model) (f : V→V) : Prop :=
  Function.Injective f ∧
  (∀ v,bit m (f 10) (f v)=true ↔ v=0∨v=1) ∧
  (∀ v,bit m (f 0) (f v)=true ↔ v=10∨v=2∨v=3) ∧
  (∀ v,bit m (f 1) (f v)=true ↔ v=10∨v=(BTargets c).1∨v=(BTargets c).2)

instance (c : Fin 3) (m : Model) (f : V→V) : Decidable (LabeledOK c m f) := by
  unfold LabeledOK
  infer_instance

def modelFlags (m : Model) (f : V→V) : List Bool :=
  (List.finRange 28).map (fun i=>bit m (f (pair i).1) (f (pair i).2))

private theorem labeled_iso (H : SimpleGraph V) [DecidableRel H.Adj] {c : Fin 3}
    (fix : Fixed H c) (port : PortAnchored H)
    {m : Model} {f : V→V} (ok : LabeledOK c m f)
    (flagsEq : (List.finRange 28).map (assignment H)=modelFlags m f) :
    Nonempty (H ≃g model m) := by
  let e : V≃V := Equiv.ofBijective f ⟨ok.1,Finite.injective_iff_surjective.mp ok.1⟩
  have A (a b : V) (ab : a.val<b.val) : (model m).Adj (e a) (e b) ↔ H.Adj a b := by
    by_cases p : b=10
    · subst b
      rw [(model m).adj_comm,H.adj_comm]
      change (bit m (f 10) (f a)=true) ↔ H.Adj 10 a
      rw [ok.2.1,port]
    by_cases p0 : a=0
    · subst a
      change (bit m (f 0) (f b)=true) ↔ H.Adj 0 b
      rw [ok.2.2.1,fix.1]
    by_cases p1 : a=1
    · subst a
      change (bit m (f 1) (f b)=true) ↔ H.Adj 1 b
      rw [ok.2.2.2,fix.2]
    have aI : Inner a := by
      have hb : b.val≠10 := fun h=>p (Fin.ext h)
      have ha0 : a.val≠0 := fun h=>p0 (Fin.ext h)
      have ha1 : a.val≠1 := fun h=>p1 (Fin.ext h)
      have j := b.isLt
      unfold Inner
      omega
    have bI : Inner b := by
      have hb : b.val≠10 := fun h=>p (Fin.ext h)
      have j := b.isLt
      obtain ⟨h,_⟩ := aI
      unfold Inner
      omega
    have B := (List.map_inj_left.mp flagsEq) (atom a b) (List.mem_finRange _)
    change assignment H (atom a b)=bit m (f (pair (atom a b)).1) (f (pair (atom a b)).2) at B
    unfold assignment at B
    rw [atom_pair a b aI bI ab] at B
    change decide (H.Adj a b)=bit m (f a) (f b) at B
    change bit m (f a) (f b)=true ↔ H.Adj a b
    rw [←B,decide_eq_true_eq]
  refine ⟨⟨e,?_⟩⟩
  intro a b
  rcases lt_trichotomy a.val b.val with ne|same|ne
  · exact A a b ne
  · obtain rfl : a=b := Fin.ext same
    simp
  · rw [(model m).adj_comm,H.adj_comm]
    exact A b a ne

inductive Origin
  | degree : V → List Bool → Origin
  | triangle : V → V → V → Origin
  | star : V → V → V → Origin
  | sorted : V → V → List Bool → List Bool → Origin
  | excluded : Model → (V→V) → Origin
  deriving Inhabited

def StarRow (c : Fin 3) (k v : V) : Prop :=
  (k=0 ∧ (v=2∨v=3)) ∨ (k=1 ∧ (v=(BTargets c).1∨v=(BTargets c).2))
instance (c : Fin 3) (k v : V) : Decidable (StarRow c k v) := by
  unfold StarRow; infer_instance

def Origin.Valid (c : Fin 3) : Origin→Prop
  | .degree v xs => Inner v ∧ xs.length=(incident v).length ∧ tally xs≠target c v
  | .triangle a b d => Inner a ∧ Inner b ∧ Inner d ∧ a.val<b.val ∧ b.val<d.val
  | .star w a b => Inner a ∧ Inner b ∧ a.val<b.val ∧ StarRow c w a ∧ StarRow c w b
  | .sorted v w l r => Free c v ∧ Free c w ∧ v.val<w.val ∧ l.length=(major c).length ∧
      r.length=(major c).length ∧ bitsKey r<bitsKey l
  | .excluded m f => LabeledOK c m f

instance (c : Fin 3) (o : Origin) : Decidable (o.Valid c) := by
  cases o <;> unfold Origin.Valid <;> infer_instance

def Origin.clause (c : Fin 3) : Origin→List (Literal Atom)
  | .degree v xs => ban (incident v) xs
  | .triangle a b d => [(atom a b,false),(atom a d,false),(atom b d,false)]
  | .star _ a b => [(atom a b,false)]
  | .sorted v w l r => ban (keyAtoms c v++keyAtoms c w) (l++r)
  | .excluded m f => ban (List.finRange 28) (modelFlags m f)

private theorem from_star (H : SimpleGraph V) {c : Fin 3} (fx : Fixed H c) {w v : V}
    (row : StarRow c w v) : H.Adj w v := by
  rcases row with ⟨rfl,s⟩|⟨rfl,s⟩
  · exact (fx.1 _).mpr (Or.inr s)
  · exact (fx.2 _).mpr (Or.inr s)

theorem origin_satisfied (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3)
    (fx : Fixed H c) (port : PortAnchored H) (degree : DegreeAnchored H)
    (tri : TriFree H) (sorted : SortedKeys H c) (excluded : ¬∃ m,Nonempty (H ≃g model m))
    (o : Origin) (valid : o.Valid c) :
    CNF.Clause.eval (assignment H) (o.clause c)=true := by
  cases o with
  | degree v xs =>
    obtain ⟨hv,ln,ne⟩ := valid
    apply clause_if_ne _ ln.symm
    intro eq
    exact ne (eq ▸ tally_degree H c fx port degree v hv)
  | triangle a b d =>
    obtain ⟨aI,bI,dI,ab,bd⟩ := valid
    have A := atom_pair a b aI bI ab
    have B := atom_pair a d aI dI (ab.trans bd)
    have D := atom_pair b d bI dI bd
    by_cases ha : H.Adj a b
    · by_cases hb : H.Adj a d
      · exact RupLite.sat_lit.mpr ⟨(atom b d,false),by simp [Origin.clause],
          by simp [RupLite.hit,assignment,D,tri a b d ha hb]⟩
      · exact RupLite.sat_lit.mpr ⟨(atom a d,false),by simp [Origin.clause],
          by simp [RupLite.hit,assignment,B,hb]⟩
    · exact RupLite.sat_lit.mpr ⟨(atom a b,false),by simp [Origin.clause],
        by simp [RupLite.hit,assignment,A,ha]⟩
  | star w a b =>
    obtain ⟨aI,bI,ab,wa,wb⟩ := valid
    have A := atom_pair a b aI bI ab
    exact RupLite.sat_lit.mpr ⟨(atom a b,false),by simp [Origin.clause],by
      simp [RupLite.hit,assignment,A,tri w a b (from_star H fx wa) (from_star H fx wb)]⟩
  | sorted v w l r =>
    obtain ⟨vf,wf,lt,ll,lr,bad⟩ := valid
    apply clause_if_ne _ (by simp [keyAtoms,ll,lr])
    intro both
    rw [List.map_append] at both
    have eqL : (keyAtoms c v).map (assignment H)=l := by
      have t := congrArg (List.take (major c).length) both
      simpa [List.take_append_of_le_length,keyAtoms,ll] using t
    have eqR : (keyAtoms c w).map (assignment H)=r := by
      rw [eqL] at both
      exact List.append_cancel_left both
    have hl := key_of_assignment H vf
    have hr := key_of_assignment H wf
    rw [eqL] at hl
    rw [eqR] at hr
    exact (Nat.not_lt_of_ge (sorted v w vf wf lt)) (hl ▸ hr ▸ bad)
  | excluded m f =>
    apply clause_if_ne _ (by simp [modelFlags])
    intro both
    exact excluded ⟨m,labeled_iso H fx port valid both⟩

#print axioms origin_satisfied
end CubicAttachment.ElevenPort
