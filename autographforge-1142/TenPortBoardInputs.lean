import TenPortBoardLogic

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

def selected (a : V) (w : ℕ) : List Atom := (incident a).filter (fun i=>w.testBit i.val)
def Flat (m : Profile) (a b : V) : Prop :=
  (a=(targets8 m).1 ∧ b=(targets8 m).2) ∨ (a=(targets9 m).1 ∧ b=(targets9 m).2)
instance (m : Profile) (a b : V) : Decidable (Flat m a b) := by unfold Flat; infer_instance

inductive Origin
  | upper (v : V) (mask : ℕ)
  | lower (v : V) (mask : ℕ)
  | tri (a b c : V)
  | flat (a b : V)
  | sorted (a b : V) (x y : ℕ)
  | excluded (w : ℕ)
  deriving Inhabited

def candidateWords : Profile→List ℕ := ![[57241633,81424417,82161697,56012833,85839905,45010977,78706712,53540888,53049368,77232152,77969432,51820568,76494872,51329048,70637592,20568088,37148696,12245016,69163032,36657176,18847768,11507736,14317648,15054928,18733136],[57241632,81424416,82161696,56012832,85839904,45010976],[118949380,111609348,94045700,61539844,45028360,41358344,16454664,33163408,29034000,45024832],[127993350,128976010,216073482,190907658,127993098,112235018,82971658,61903882,82876426,57710602,61998610,32640018,82874914,32543778,61900354,216073356,190907532,127992972,126027020,207718924,157387788,94473228,81988620,81893388,61015572,157387284,31656980,31561748,81891876,127992216,61998232,61903000,61015320,94472472,78841368,53675544,53643800,45257240,28478488,78698520,53532696,57803944,57708712,207717160,56821032,53642792,41062952,24284200,53531688,112231112,81889608,45254216,41060936,15895624,45143112,32638128,32542896,157385520,94470960,31655216,28476976,24283696,15897136,28365872,61899472,31557968,82871008,57705184,81888096,78693984,53528160]]

def Included (m : Profile) (w : ℕ) : Prop := w∈candidateWords m
instance (m : Profile) (w : ℕ) : Decidable (Included m w) := by unfold Included; infer_instance

def Origin.Valid (m : Profile) : Origin→Prop
  | .upper v mask => Inner v ∧ target m v < (selected v mask).length
  | .lower v mask => Inner v ∧ (incident v).length - target m v < (selected v mask).length
  | .tri a b c => Inner a ∧ Inner b ∧ Inner c ∧ a.val<b.val ∧ b.val<c.val
  | .flat a b => Inner a ∧ Inner b ∧ a.val<b.val ∧ Flat m a b
  | .sorted a b x y => Free m a ∧ Free m b ∧ a.val<b.val ∧
      bitsKey (bits (major m).length y)<bitsKey (bits (major m).length x)
  | .excluded w => Included m w

instance (m : Profile) (O : Origin) : Decidable (O.Valid m) := by
  cases O <;> unfold Origin.Valid <;> infer_instance

def ban (es : List Atom) (bs : List Bool) : List (Literal Atom) :=
  List.zipWith (fun i b=>(i,!b)) es bs

def Origin.clause (m : Profile) : Origin→List (Literal Atom)
  | .upper v mask => (selected v mask).map (fun i=>(i,false))
  | .lower v mask => (selected v mask).map (fun i=>(i,true))
  | .tri a b c => [(atom a b,false),(atom a c,false),(atom b c,false)]
  | .flat a b => [(atom a b,false)]
  | .sorted a b x y =>
    ban (keyAtoms m a ++ keyAtoms m b) (bits (major m).length x ++ bits (major m).length y)
  | .excluded w => ban (List.finRange 28) (wordFlags w)
theorem clause_if_ne (a : Atom→Bool) {es : List Atom} {bs : List Bool}
    (len : es.length=bs.length) (diff : es.map a≠bs) :
    CNF.Clause.eval a (ban es bs)=true := by
  induction es generalizing bs with
  | nil =>
    have eq : bs=[] := List.length_eq_zero_iff.mp len.symm
    exact False.elim (diff (by simp [eq]))
  | cons i es ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have len' : es.length=bs.length := by simpa using len
      change ((a i == !b) || CNF.Clause.eval a (ban es bs))=true
      by_cases eq : a i=b
      · have diff' : es.map a≠bs := fun f=>diff (by simp [eq,f])
        simp [ih len' diff']
      · cases q : a i <;> cases b <;> simp_all

private theorem clause_not_all (a : Atom→Bool) (es : List Atom) (b : Bool)
    (diff : ¬ ∀ i∈es,a i=b) : CNF.Clause.eval a (es.map (fun i=>(i,!b)))=true := by
  by_contra hn
  apply diff
  intro i hi
  by_contra qi
  apply hn
  refine RupLite.sat_lit.mpr ⟨(i,!b),List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
  cases h : a i <;> cases b <;> simp_all [RupLite.hit]

theorem origin_satisfied (H : SimpleGraph V) [DecidableRel H.Adj] (m : Profile)
    (lay : Layout H m) (deg : DegreeLayout H) (tri : TriFree H) (sorted : SortedKeys H m)
    (excluded : ∀ w,Included m w→flags H≠wordFlags w)
    (O : Origin) (valid : O.Valid m) : CNF.Clause.eval (assignment H) (O.clause m)=true := by
  cases O with
  | upper v mask =>
    obtain ⟨iv,lo⟩ := valid
    apply clause_not_all (assignment H) (selected v mask) true
    intro all
    have force : (selected v mask).countP (assignment H)=(selected v mask).length :=
      List.countP_eq_length.mpr all
    have lift : (selected v mask).countP (assignment H)≤(incident v).countP (assignment H) :=
      List.Sublist.countP_le (p:=assignment H) List.filter_sublist
    have d := (tally_countP _ _).symm.trans (tally_degree H m lay deg v iv)
    omega
  | lower v mask =>
    obtain ⟨iv,hi⟩ := valid
    apply clause_not_all (assignment H) (selected v mask) false
    intro all
    let N (i : Atom) : Bool := decide (¬ assignment H i = true)
    have force : (selected v mask).countP N=(selected v mask).length :=
      List.countP_eq_length.mpr (fun k hk=>by simp [N, all k hk])
    have lift : (selected v mask).countP N≤(incident v).countP N :=
      List.Sublist.countP_le (p:=N) List.filter_sublist
    have d := (tally_countP _ _).symm.trans (tally_degree H m lay deg v iv)
    have balance : (incident v).length=(incident v).countP (assignment H)+(incident v).countP N :=
      List.length_eq_countP_add_countP (assignment H)
    omega
  | tri a b c =>
    obtain ⟨aI,bI,cI,ab,bc⟩ := valid
    have A := atom_pair a b aI bI ab
    have B := atom_pair a c aI cI (ab.trans bc)
    have C := atom_pair b c bI cI bc
    by_cases ha : H.Adj a b
    · by_cases hb : H.Adj a c
      · exact RupLite.sat_lit.mpr ⟨(atom b c,false),by simp [Origin.clause],
          by simp [RupLite.hit,assignment,C,tri a b c ha hb]⟩
      · exact RupLite.sat_lit.mpr ⟨(atom a c,false),by simp [Origin.clause],
          by simp [RupLite.hit,assignment,B,hb]⟩
    · exact RupLite.sat_lit.mpr ⟨(atom a b,false),by simp [Origin.clause],
        by simp [RupLite.hit,assignment,A,ha]⟩
  | flat a b =>
    obtain ⟨aI,bI,ab,f⟩ := valid
    have A := atom_pair a b aI bI ab
    have F : ¬ H.Adj a b := by
      rcases f with h|h
      · exact tri 8 a b ((lay.1 a).mpr (Or.inl h.1)) ((lay.1 b).mpr (Or.inr h.2))
      · exact tri 9 a b ((lay.2 a).mpr (Or.inl h.1)) ((lay.2 b).mpr (Or.inr h.2))
    exact RupLite.sat_lit.mpr ⟨(atom a b,false),by simp [Origin.clause],
      by simp [RupLite.hit,assignment,A,F]⟩
  | sorted a b x y =>
    obtain ⟨af,bf,lt,bad⟩ := valid
    let L := bits (major m).length x
    let R := bits (major m).length y
    have lL : L.length=(major m).length := by simp [L,bits]
    have lR : R.length=(major m).length := by simp [R,bits]
    apply clause_if_ne _ (by simp [keyAtoms,lL,lR,L,R,bits])
    intro both
    change (keyAtoms m a ++ keyAtoms m b).map (assignment H)=L++R at both
    rw [List.map_append] at both
    have eqL : (keyAtoms m a).map (assignment H)=L := by
      have t := congrArg (List.take (major m).length) both
      simpa [List.take_append_of_le_length,keyAtoms,lL] using t
    have eqR : (keyAtoms m b).map (assignment H)=R := by
      rw [eqL] at both
      exact List.append_cancel_left both
    have hl := key_of_assignment H m af
    have hr := key_of_assignment H m bf
    rw [eqL] at hl
    rw [eqR] at hr
    exact (Nat.not_lt_of_ge (sorted a b af bf lt)) (hl ▸ hr ▸ bad)
  | excluded w =>
    apply clause_if_ne _ (by simp [wordFlags])
    exact excluded w valid

#print axioms origin_satisfied
end CubicAttachment.TenTwoExit
