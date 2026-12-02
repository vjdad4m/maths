import ThirteenBoardLogic

/-! Every trusted input clause is checked against its graph-theoretic source. -/
namespace CubicAttachment.ThirteenPort.Normalize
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
  apply congrArg bitsKey
  apply List.map_congr_left
  intro a ha
  have P := before_pivot c a ha
  have R : a.val<v.val := P.2.trans_le free.1
  simp [assignment,atom_pair a v P.1 (free_inner c v free) R]

def flags (H : SimpleGraph V) [DecidableRel H.Adj] : List Bool :=
  (List.finRange 45).map (assignment H)

theorem anchored_adj_eq (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj]
    {c : Fin 3} (hf : Fixed H c) (jf : Fixed J c) (hp : PortAnchored H) (jp : PortAnchored J)
    (same : flags H=flags J) : H=J := by
  have one (a b : V) (lt : a.val<b.val) : H.Adj a b↔J.Adj a b := by
    by_cases big : b=12
    · subst b
      rw [H.adj_comm,J.adj_comm,hp,jp]
    by_cases low : a=0
    · subst a
      rw [hf.1,jf.1]
    by_cases low' : a=1
    · subst a
      rw [hf.2,jf.2]
    have not12 : b.val≠12 := fun e=>big (Fin.ext e)
    have not0 : a.val≠0 := fun e=>low (Fin.ext e)
    have not1 : a.val≠1 := fun e=>low' (Fin.ext e)
    have cap := b.isLt
    have aI : Inner a := by unfold Inner; omega
    have bI : Inner b := by unfold Inner; omega
    unfold flags at same
    have E := (List.map_inj_left.mp same) (atom a b) (List.mem_finRange _)
    simpa only [assignment,atom_pair a b aI bI lt,decide_eq_decide] using E
  ext a b
  rcases lt_trichotomy a.val b.val with lt|eq|gt
  · exact one a b lt
  · obtain rfl : a=b := Fin.ext eq
    simp
  · rw [H.adj_comm,J.adj_comm]
    exact one b a gt

inductive Origin
  | degree : V → List Bool → Origin
  | triangle : V → V → V → Origin
  | star : V → V → V → Origin
  | sorted : V → V → List Bool → List Bool → Origin
  | excluded : List Bool → Origin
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
  | .excluded xs => xs.length=45

instance (c : Fin 3) (o : Origin) : Decidable (o.Valid c) := by
  cases o <;> unfold Origin.Valid <;> infer_instance

def Origin.clause (c : Fin 3) : Origin→List (Literal Atom)
  | .degree v xs => ban (incident v) xs
  | .triangle a b d => [(atom a b,false),(atom a d,false),(atom b d,false)]
  | .star _ a b => [(atom a b,false)]
  | .sorted v w l r => ban (keyAtoms c v++keyAtoms c w) (l++r)
  | .excluded xs => ban (List.finRange 45) xs

private theorem from_star (H : SimpleGraph V) {c : Fin 3} (fx : Fixed H c) {w v : V}
    (row : StarRow c w v) : H.Adj w v := by
  rcases row with ⟨rfl,s⟩|⟨rfl,s⟩
  · exact (fx.1 _).mpr (Or.inr s)
  · exact (fx.2 _).mpr (Or.inr s)

theorem origin_satisfied (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3)
    (fx : Fixed H c) (port : PortAnchored H) (degree : DegreeAnchored H)
    (tri : TriFree H) (sorted : SortedKeys H c)
    (o : Origin) (valid : o.Valid c)
    (excluded : ∀ r,o=.excluded r→flags H≠r) :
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
  | excluded r =>
    apply clause_if_ne _ (by simpa using (show r.length=45 from valid).symm)
    exact excluded r rfl

#print axioms origin_satisfied
end CubicAttachment.ThirteenPort.Normalize
