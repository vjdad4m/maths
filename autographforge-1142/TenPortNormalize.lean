import ThirteenNormalize

/-! Four possible local layouts of two distinguished degree-two vertices. -/
namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

abbrev V := Fin 10
abbrev Profile := Fin 4

def targets8 : Profile→V×V := ![(9,0),(0,1),(0,1),(0,1)]
def targets9 : Profile→V×V := ![(8,1),(0,1),(0,2),(2,3)]

def Layout (H : SimpleGraph V) (m : Profile) : Prop :=
  (∀ a,H.Adj 8 a ↔ a=(targets8 m).1 ∨ a=(targets8 m).2) ∧
  (∀ a,H.Adj 9 a ↔ a=(targets9 m).1 ∨ a=(targets9 m).2)

def DegreeLayout (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ a,H.degree a=if a=8∨a=9 then 2 else 3

def TriFree (H : SimpleGraph V) : Prop := ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c

variable (H : SimpleGraph V) [DecidableRel H.Adj]

omit [DecidableRel H.Adj] in
private theorem render (F : Equiv.Perm V) (m : Profile) (p q : V)
    (ep : F 8=p) (eq : F 9=q)
    (P : ∀ a,H.Adj p a ↔ a=F (targets8 m).1 ∨ a=F (targets8 m).2)
    (Q : ∀ a,H.Adj q a ↔ a=F (targets9 m).1 ∨ a=F (targets9 m).2) :
    Layout (H.comap F) m := by
  constructor
  · intro j
    change H.Adj (F 8) (F j) ↔ _
    rw [ep,P,F.injective.eq_iff,F.injective.eq_iff]
  · intro j
    change H.Adj (F 9) (F j) ↔ _
    rw [eq,Q,F.injective.eq_iff,F.injective.eq_iff]

omit [DecidableRel H.Adj] in
private theorem case0 (p q a b : V)
    (pq : p≠q) (pa : p≠a) (pb : p≠b) (qa : q≠a) (qb : q≠b) (ab : a≠b)
    (P : ∀ j,H.Adj p j ↔ j=q ∨ j=a)
    (Q : ∀ j,H.Adj q j ↔ j=p ∨ j=b) :
    ∃ F : Equiv.Perm V,F 8=p ∧ F 9=q ∧ Layout (H.comap F) 0 := by
  let f : Fin 4→V := ![8,9,0,1]
  let g : Fin 4→V := ![p,q,a,b]
  have fi : Function.Injective f := by decide +revert
  have gi : Function.Injective g := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [g,ne_comm]
  obtain ⟨F,L⟩ := ThirteenPort.Normalize.perm_extends f g fi gi
  have pF : F 8=p := L 0
  have qF : F 9=q := L 1
  have aF : F 0=a := L 2
  have bF : F 1=b := L 3
  refine ⟨F,pF,qF,render H F _ p q pF qF ?_ ?_⟩
  · intro j; change H.Adj p j ↔ j=F 9 ∨ j=F 0
    simpa only [qF,aF] using P j
  · intro j; change H.Adj q j ↔ j=F 8 ∨ j=F 1
    simpa only [pF,bF] using Q j

omit [DecidableRel H.Adj] in
private theorem case1 (p q a b : V)
    (pq : p≠q) (pa : p≠a) (pb : p≠b) (qa : q≠a) (qb : q≠b) (ab : a≠b)
    (P : ∀ j,H.Adj p j ↔ j=a ∨ j=b)
    (Q : ∀ j,H.Adj q j ↔ j=a ∨ j=b) :
    ∃ F : Equiv.Perm V,F 8=p ∧ F 9=q ∧ Layout (H.comap F) 1 := by
  let f : Fin 4→V := ![8,9,0,1]
  let g : Fin 4→V := ![p,q,a,b]
  have fi : Function.Injective f := by decide +revert
  have gi : Function.Injective g := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [g,ne_comm]
  obtain ⟨F,L⟩ := ThirteenPort.Normalize.perm_extends f g fi gi
  have pF : F 8=p := L 0
  have qF : F 9=q := L 1
  have aF : F 0=a := L 2
  have bF : F 1=b := L 3
  refine ⟨F,pF,qF,render H F _ p q pF qF ?_ ?_⟩
  · intro j; change H.Adj p j ↔ j=F 0 ∨ j=F 1
    simpa only [aF,bF] using P j
  · intro j; change H.Adj q j ↔ j=F 0 ∨ j=F 1
    simpa only [aF,bF] using Q j

omit [DecidableRel H.Adj] in
private theorem case2 (p q a b c : V)
    (pq : p≠q) (pa : p≠a) (pb : p≠b) (pc : p≠c) (qa : q≠a) (qb : q≠b) (qc : q≠c) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (P : ∀ j,H.Adj p j ↔ j=a ∨ j=b)
    (Q : ∀ j,H.Adj q j ↔ j=a ∨ j=c) :
    ∃ F : Equiv.Perm V,F 8=p ∧ F 9=q ∧ Layout (H.comap F) 2 := by
  let f : Fin 5→V := ![8,9,0,1,2]
  let g : Fin 5→V := ![p,q,a,b,c]
  have fi : Function.Injective f := by decide +revert
  have gi : Function.Injective g := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [g,ne_comm]
  obtain ⟨F,L⟩ := ThirteenPort.Normalize.perm_extends f g fi gi
  have pF : F 8=p := L 0
  have qF : F 9=q := L 1
  have aF : F 0=a := L 2
  have bF : F 1=b := L 3
  have cF : F 2=c := L 4
  refine ⟨F,pF,qF,render H F _ p q pF qF ?_ ?_⟩
  · intro j; change H.Adj p j ↔ j=F 0 ∨ j=F 1
    simpa only [aF,bF] using P j
  · intro j; change H.Adj q j ↔ j=F 0 ∨ j=F 2
    simpa only [aF,cF] using Q j

omit [DecidableRel H.Adj] in
private theorem case3 (p q a b c d : V)
    (pq : p≠q) (pa : p≠a) (pb : p≠b) (pc : p≠c) (pd : p≠d) (qa : q≠a) (qb : q≠b) (qc : q≠c) (qd : q≠d) (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (P : ∀ j,H.Adj p j ↔ j=a ∨ j=b)
    (Q : ∀ j,H.Adj q j ↔ j=c ∨ j=d) :
    ∃ F : Equiv.Perm V,F 8=p ∧ F 9=q ∧ Layout (H.comap F) 3 := by
  let f : Fin 6→V := ![8,9,0,1,2,3]
  let g : Fin 6→V := ![p,q,a,b,c,d]
  have fi : Function.Injective f := by decide +revert
  have gi : Function.Injective g := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [g,ne_comm]
  obtain ⟨F,L⟩ := ThirteenPort.Normalize.perm_extends f g fi gi
  have pF : F 8=p := L 0
  have qF : F 9=q := L 1
  have aF : F 0=a := L 2
  have bF : F 1=b := L 3
  have cF : F 2=c := L 4
  have dF : F 3=d := L 5
  refine ⟨F,pF,qF,render H F _ p q pF qF ?_ ?_⟩
  · intro j; change H.Adj p j ↔ j=F 0 ∨ j=F 1
    simpa only [aF,bF] using P j
  · intro j; change H.Adj q j ↔ j=F 2 ∨ j=F 3
    simpa only [cF,dF] using Q j


private theorem two_neighbors (p : V) (deg : H.degree p=2) :
    ∃ a b : V,a≠b ∧ (∀ x,H.Adj p x ↔ x=a∨x=b) := by
  have d : (H.neighborFinset p).card=2 := (H.card_neighborFinset_eq_degree p).trans deg
  obtain ⟨a,b,ab,ns⟩ := card_eq_two.mp d
  exact ⟨a,b,ab,fun x=>by rw [←H.mem_neighborFinset,ns,mem_insert,mem_singleton]⟩

private theorem fixed_two (p a b : V) (deg : H.degree p=2)
    (ab : a≠b) (pa : H.Adj p a) (pb : H.Adj p b) :
    ∀ x,H.Adj p x ↔ x=a∨x=b := by
  have sub : ({a,b} : Finset V)⊆H.neighborFinset p := by
    intro x h
    rcases mem_insert.mp h with rfl|e
    · exact (H.mem_neighborFinset _ _).mpr pa
    · obtain rfl := mem_singleton.mp e
      exact (H.mem_neighborFinset _ _).mpr pb
  have cab : ({a,b} : Finset V).card=2 := card_pair ab
  have cb : (H.neighborFinset p).card=2 := (H.card_neighborFinset_eq_degree p).trans deg
  have Q : ({a,b} : Finset V)=H.neighborFinset p :=
    eq_of_subset_of_card_le sub (by rw [cab,cb])
  intro x
  rw [←H.mem_neighborFinset,←Q,mem_insert,mem_singleton]

private theorem has_other (p a : V) (d : H.degree p=2) (pa : H.Adj p a) :
    ∃ b : V,b≠a ∧ (∀ x,H.Adj p x ↔ x=a∨x=b) := by
  obtain ⟨u,v,ne,M⟩ := two_neighbors H p d
  rcases (M a).mp pa with e|e
  · subst u; exact ⟨v,ne.symm,M⟩
  · subst v; exact ⟨u,ne,fun x=>(M x).trans or_comm⟩

theorem normalize_two_ports (p q : V) (ne : p≠q)
    (dp : H.degree p=2) (dq : H.degree q=2) (tri : TriFree H) :
    ∃ m : Profile,∃ F : Equiv.Perm V,F 8=p ∧ F 9=q ∧ Layout (H.comap F) m := by
  by_cases pq : H.Adj p q
  · obtain ⟨a,aq,P⟩ := has_other H p q dp pq
    obtain ⟨b,bp,Q⟩ := has_other H q p dq pq.symm
    have pa := (P a).mpr (Or.inr rfl)
    have qb := (Q b).mpr (Or.inr rfl)
    have ab : a≠b := fun e=>tri p q a pq pa (e.symm ▸ qb)
    exact ⟨0,case0 H p q a b ne pa.ne bp.symm aq.symm qb.ne ab P Q⟩
  · obtain ⟨a,b,ab,P⟩ := two_neighbors H p dp
    have pa := (P a).mpr (Or.inl rfl)
    have pb := (P b).mpr (Or.inr rfl)
    have qa : q≠a := fun e=>pq (e.symm ▸ pa)
    have qb : q≠b := fun e=>pq (e.symm ▸ pb)
    by_cases Qa : H.Adj q a
    · by_cases Qb : H.Adj q b
      · exact ⟨1,case1 H p q a b ne pa.ne pb.ne qa qb ab P
          (fixed_two H q a b dq ab Qa Qb)⟩
      · obtain ⟨c,ca,Q⟩ := has_other H q a dq Qa
        have qc := (Q c).mpr (Or.inr rfl)
        have pc : p≠c := fun e=>pq (e.symm ▸ qc).symm
        have bc : b≠c := fun e=>Qb (e.symm ▸ qc)
        exact ⟨2,case2 H p q a b c ne pa.ne pb.ne pc qa qb qc.ne ab ca.symm bc P Q⟩
    · by_cases Qb : H.Adj q b
      · obtain ⟨c,cb,Q⟩ := has_other H q b dq Qb
        have qc := (Q c).mpr (Or.inr rfl)
        have pc : p≠c := fun e=>pq (e.symm ▸ qc).symm
        have ac : a≠c := fun e=>Qa (e.symm ▸ qc)
        exact ⟨2,case2 H p q b a c ne pb.ne pa.ne pc qb qa qc.ne ab.symm cb.symm ac
          (fun x=>(P x).trans or_comm) Q⟩
      · obtain ⟨c,d,cd,Q⟩ := two_neighbors H q dq
        have qc := (Q c).mpr (Or.inl rfl)
        have qd := (Q d).mpr (Or.inr rfl)
        have pc : p≠c := fun e=>pq (e.symm ▸ qc).symm
        have pd : p≠d := fun e=>pq (e.symm ▸ qd).symm
        have ac : a≠c := fun e=>Qa (e.symm ▸ qc)
        have ad : a≠d := fun e=>Qa (e.symm ▸ qd)
        have bc : b≠c := fun e=>Qb (e.symm ▸ qc)
        have bd : b≠d := fun e=>Qb (e.symm ▸ qd)
        exact ⟨3,case3 H p q a b c d ne pa.ne pb.ne pc pd qa qb qc.ne qd.ne ab ac ad bc bd cd P Q⟩

#print axioms normalize_two_ports
end CubicAttachment.TenTwoExit
