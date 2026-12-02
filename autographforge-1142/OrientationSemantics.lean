import OrientationFormula
import OrientationGeometry

namespace PlanarObstructionData
open Finset
open Std.Sat Std.Tactic.BVDecide.LRAT.Internal
open PlanarCertificates OrientationGeometry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000

def Generic (p : V→Point) : Prop :=
  ∀ a b c,a≠b → a≠c → b≠c → D (p a) (p b) (p c)≠0

def NoCross (p : V→Point) : Prop :=
  ∀ a b c d,(a,b)∈edgeList → (c,d)∈edgeList → [a,b,c,d].Nodup →
    ¬∃ x,Segment (p a) (p b) x ∧ Segment (p c) (p d) x

noncomputable def assign (p : V→Point) (a : PosFin 36) : Bool :=
  let v := table (index a)
  positive (D (p v.1) (p v.2.1) (p v.2.2))

noncomputable def ev (p : V→Point) (z : Int) : Bool :=
  assign p (intLit z).1 == (intLit z).2

def InRange (z : Int) : Prop := z≠0 ∧ z.natAbs<36

theorem inRange_neg {z : Int} (h : InRange z) : InRange (-z) :=
  ⟨neg_ne_zero.mpr h.1,by simpa using h.2⟩

theorem ev_neg (p : V→Point) {z : Int} (r : InRange z) : ev p (-z)=!ev p z := by
  obtain ⟨a,b⟩ := flip_lit z r.1 r.2
  unfold ev
  rw [a,b]
  cases assign p (intLit z).1 <;> cases (intLit z).2 <;> rfl

private theorem cycle_det (p : V→Point) {a b c : V} {t : V×V×V}
    (h : sameCyclic a b c t) : D (p a) (p b) (p c)=D (p t.1) (p t.2.1) (p t.2.2) := by
  obtain ⟨u,v,w⟩ := t
  rcases h with l|m|n
  · simp only [Prod.mk.injEq] at l
    obtain ⟨rfl,rfl,rfl⟩ := l
    rfl
  · simp only [Prod.mk.injEq] at m
    obtain ⟨rfl,rfl,rfl⟩ := m
    exact rotate _ _ _
  · simp only [Prod.mk.injEq] at n
    obtain ⟨rfl,rfl,rfl⟩ := n
    rw [rotate,rotate]

theorem ev_code (p : V→Point) (h : Generic p) {a b c : V}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ev p (code a b c)=positive (D (p a) (p b) (p c)) := by
  let l := intLit (code a b c)
  let t := table (index l.1)
  have hc := code_is_valid a b c ab ac bc
  change (if l.2 then sameCyclic a b c t else sameCyclic a c b t) at hc
  change (positive (D (p t.1) (p t.2.1) (p t.2.2)) == l.2) = _
  cases E : l.2
  · have H : sameCyclic a c b t := by simpa [E] using hc
    rw [←cycle_det p H,swapLast,pos_neg (h a b c ab ac bc)]
    cases positive (D (p a) (p b) (p c)) <;> rfl
  · have H : sameCyclic a b c t := by simpa [E] using hc
    rw [←cycle_det p H]
    cases positive (D (p a) (p b) (p c)) <;> rfl

private theorem rows_len (n : ℕ) {bs : List Bool} (h : bs∈rows n) : bs.length=n := by
  induction n generalizing bs with
  | zero =>
    have e : bs=[] := by simpa [rows] using h
    simp [e]
  | succ n ih =>
    simp only [rows,List.mem_append,List.mem_map] at h
    rcases h with ⟨a,ma,rfl⟩|⟨a,ma,rfl⟩ <;> simp [ih ma]

private theorem clash (p : V→Point) (zs : List Int) (bs : List Bool)
    (len : zs.length=bs.length) (ok : ∀ z∈zs,InRange z)
    (diff : zs.map (ev p)≠bs) :
    CNF.Clause.eval (assign p) ((ban zs bs).map intLit)=true := by
  induction zs generalizing bs with
  | nil =>
    have e : bs=[] := List.length_eq_zero_iff.mp len.symm
    exact False.elim (diff (by simp [e]))
  | cons z zs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have len' : zs.length=bs.length := by simpa using len
      have valid := ok z (by simp)
      have ok' (w : Int) (hw : w∈zs) := ok w (List.mem_cons_of_mem _ hw)
      have E :
          CNF.Clause.eval (assign p) ((ban (z::zs) (b::bs)).map intLit) =
            (ev p (if b then -z else z) || CNF.Clause.eval (assign p) ((ban zs bs).map intLit)) := rfl
      rw [E]
      by_cases h : ev p z=b
      · have d : zs.map (ev p)≠bs := fun e=>diff (by simp [h,e])
        simp [ih bs len' ok' d]
      · have first : ev p (if b then -z else z)=true := by
          cases b with
          | false =>
            simp only [Bool.false_eq_true,if_false]
            exact Bool.eq_true_of_not_eq_false h
          | true =>
            simp only [if_true,ev_neg p valid,Bool.not_eq_true']
            exact Bool.eq_false_of_not_eq_true h
        simp [first]

private theorem rule_gp_legal (p : V→Point) (hp : Generic p)
    {i j k l m : V} (nd : [i,j,k,l,m].Nodup) :
    gpForbidden ((coords (.gp i j k l m)).map (ev p))=false := by
  simp [List.nodup_cons] at nd
  obtain ⟨⟨ij,ik,il,im⟩,⟨jk,jl,jm⟩,⟨kl,km⟩,lm⟩ := nd
  simp only [coords,List.map_cons,List.map_nil,ev_code p hp ij ik jk,ev_code p hp il im lm,
    ev_code p hp ij il jl,ev_code p hp ik im km,ev_code p hp ij im jm,ev_code p hp ik il kl]
  let a := D (p i) (p j) (p k)
  let b := D (p i) (p l) (p m)
  let c := D (p i) (p j) (p l)
  let d := D (p i) (p k) (p m)
  let e := D (p i) (p j) (p m)
  let f := D (p i) (p k) (p l)
  have ha : a≠0 := hp i j k ij ik jk
  have hb : b≠0 := hp i l m il im lm
  have hc : c≠0 := hp i j l ij il jl
  have hd : d≠0 := hp i k m ik im km
  have he : e≠0 := hp i j m ij im jm
  have hf : f≠0 := hp i k l ik il kl
  have sum : a*b + -(c*d) + e*f=0 := by
    rw [←sub_eq_add_neg]
    exact plucker _ _ _ _ _
  have bad := signs_not_all_same3 (mul_ne_zero ha hb) (neg_ne_zero.mpr (mul_ne_zero hc hd))
    (mul_ne_zero he hf) sum
  change gpForbidden [positive a,positive b,positive c,positive d,positive e,positive f]=false
  simp only [gpForbidden,List.getElem!_cons_zero,List.getElem!_cons_succ]
  rw [pos_neg (mul_ne_zero hc hd),pos_product ha hb,pos_product hc hd,pos_product he hf] at bad
  have M : (!positive c == positive d) = (positive c != positive d) := by
    cases positive c <;> cases positive d <;> rfl
  rw [M] at bad
  simpa using bad

private theorem rule_aff_legal (p : V→Point) (hp : Generic p)
    {a b c d : V} (nd : [a,b,c,d].Nodup) :
    ¬((coords (.aff a b c d)).map (ev p)∈forbidden (.aff a b c d)) := by
  simp [List.nodup_cons] at nd
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := nd
  let A := D (p a) (p b) (p c)
  let B := D (p a) (p b) (p d)
  let C := D (p a) (p c) (p d)
  let T := D (p b) (p c) (p d)
  have Ac : A≠0 := hp a b c ab ac bc
  have Bd : B≠0 := hp a b d ab ad bd
  have Cc : C≠0 := hp a c d ac ad cd
  have Td : T≠0 := hp b c d bc bd cd
  have balance : A+(-B)+C+(-T)=0 := by
    rw [←sub_eq_add_neg,←sub_eq_add_neg]
    exact affine _ _ _ _
  have bad := signs_not_all_same4 Ac (neg_ne_zero.mpr Bd) Cc (neg_ne_zero.mpr Td) balance
  rw [pos_neg Bd,pos_neg Td] at bad
  intro M
  simp only [coords,List.map_cons,List.map_nil,ev_neg p (code_in_bounds a b d ab ad bd),
    ev_neg p (code_in_bounds b c d bc bd cd),ev_code p hp ab ac bc,ev_code p hp ab ad bd,
    ev_code p hp ac ad cd,ev_code p hp bc bd cd] at M
  change [positive A,!positive B,positive C,!positive T]∈_ at M
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at M
  rcases M with eq|eq
  all_goals
    have e0 := congrArg (fun xs : List Bool=>xs[0]!) eq
    have e1 := congrArg (fun xs : List Bool=>xs[1]!) eq
    have e2 := congrArg (fun xs : List Bool=>xs[2]!) eq
    have e3 := congrArg (fun xs : List Bool=>xs[3]!) eq
    simp only [List.getElem!_cons_zero,List.getElem!_cons_succ] at e0 e1 e2 e3
    exact bad ⟨e0.trans e1.symm,e0.trans e2.symm,e0.trans e3.symm⟩

private theorem rule_cross_legal (p : V→Point) (hp : Generic p) (nc : NoCross p)
    {a b c d : V} (nd : [a,b,c,d].Nodup) (e : (a,b)∈edgeList) (f : (c,d)∈edgeList) :
    ¬((coords (.cross a b c d)).map (ev p)∈forbidden (.cross a b c d)) := by
  intro M
  have o := nd
  simp [List.nodup_cons] at o
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := o
  simp only [forbidden, List.mem_map,coords,List.map_cons,List.map_nil,
    ev_code p hp ab ac bc,ev_code p hp ab ad bd,
    ev_code p hp cd (Ne.symm ac) (Ne.symm ad),ev_code p hp cd (Ne.symm bc) (Ne.symm bd)] at M
  obtain ⟨r,hr,M⟩ := M
  have a1 : positive (D (p a) (p b) (p c))≠positive (D (p a) (p b) (p d)) := by
    simp only [List.cons.injEq] at M
    rw [←M.1,←M.2.1]
    cases r[0]! <;> decide
  have a2 : positive (D (p c) (p d) (p a))≠positive (D (p c) (p d) (p b)) := by
    simp only [List.cons.injEq] at M
    rw [←M.2.2.1,←M.2.2.2.1]
    cases r[1]! <;> decide
  have prod1 := opposite_sign_product (hp a b c ab ac bc) (hp a b d ab ad bd) a1
  have prod2 := opposite_sign_product (hp c d a cd (Ne.symm ac) (Ne.symm ad))
    (hp c d b cd (Ne.symm bc) (Ne.symm bd)) a2
  exact nc a b c d e f nd (crossing prod1 prod2)

theorem all_ranges : ∀ i, ∀ z∈coords (rules i),InRange z := by
  let _ : DecidablePred InRange := fun _=>inferInstanceAs (Decidable (_ ∧ _))
  decide

theorem clause_valid (p : V→Point) (hp : Generic p) (nc : NoCross p)
    (i : Fin 166) (clause : List Int) (h : clause∈ruleClauses (rules i)) :
    CNF.Clause.eval (assign p) (clause.map intLit)=true := by
  have adm := all_admissible i
  have domain := all_ranges i
  generalize e : rules i=r at h adm domain
  obtain ⟨bs,M,rfl⟩ := List.mem_map.mp h
  have length : (coords r).length=bs.length := by
    cases r with
    | gp =>
      simp only [coords,List.length_cons,List.length_nil]
      exact (rows_len 6 (List.mem_filter.mp M).1).symm
    | aff =>
      simp [forbidden] at M
      rcases M with rfl|rfl <;> rfl
    | cross =>
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp M
      rfl
  apply clash p _ _ length domain
  cases r with
  | gp a b c d e =>
    intro eq
    have H := (List.mem_filter.mp M).2
    rw [←eq,rule_gp_legal p hp adm.1] at H
    contradiction
  | aff a b c d =>
    intro eq
    exact rule_aff_legal p hp adm.1 (eq.symm ▸ M)
  | cross a b c d =>
    intro eq
    exact rule_cross_legal p hp nc adm.1 adm.2.1 adm.2.2 (eq.symm ▸ M)

theorem cnf_from_geometry (p : V→Point) (hp : Generic p) (nc : NoCross p) :
    inputCnf.Sat (assign p) := by
  rw [CNF.sat_def]
  apply Array.all_eq_true.mpr
  intro j hj
  have hj' : j<input.size := by simpa only [inputCnf,Array.size_map] using hj
  have h : input[j]∈generated.toList := by
    rw [diagram_formula]
    exact Array.getElem_mem_toList hj'
  change input[j]∈(List.ofFn rules).flatMap ruleClauses at h
  obtain ⟨r,fr,cr⟩ := List.mem_flatMap.mp h
  obtain ⟨i,ie⟩ := List.mem_ofFn.mp fr
  rw [←ie] at cr
  simpa only [inputCnf,Array.getElem_map] using clause_valid p hp nc i input[j] cr

#print axioms cnf_from_geometry
end PlanarObstructionData
