import TwinRingExact

/-! Exact total forcing number for the twin-block rings. Without a surplus
seed, every block has just one chosen center and one chosen port. Adding the
other center only in blocks whose two chosen ports are paired gives a
proper forcing-closed set containing that entire configuration. -/
namespace TwinRingTotalExact
open Finset SimpleGraph TwinRing TwinRing.Slot
abbrev Block (t : ℕ) := I t × Bool
abbrev Role := Bool ⊕ Fin 3
private def slot : Bool → Role → Slot
 | false,.inl false => LA | false,.inl true => LB
 | true,.inl false => RA | true,.inl true => RB
 | false,.inr j => if j=0 then LP else if j=1 then LQ else LX
 | true,.inr j => if j=0 then RP else if j=1 then RQ else RX
private def side : Slot → Bool
 | LA|LB|LP|LQ|LX => false
 | _ => true
private def role : Slot → Role
 | LA|RA => .inl false | LB|RB => .inl true
 | LP|RP => .inr 0 | LQ|RQ => .inr 1 | LX|RX => .inr 2
private def group {t} (x : V t) : Block t := (x.1,side x.2)
private def place {t} (g : Block t) (r : Role) : V t := (g.1,slot g.2 r)
private abbrev C {t} (g : Block t) (b : Bool) := place g (.inl b)
private abbrev P {t} (g : Block t) (j : Fin 3) := place g (.inr j)
private theorem side_slot : ∀ b r, side (slot b r)=b := by decide
private theorem role_slot : ∀ b r, role (slot b r)=r := by decide
@[simp] private theorem group_place {t} (g : Block t) (r : Role) : group (place g r)=g := by simp [group,place,side_slot]
@[simp] private theorem role_place {t} (g : Block t) (r : Role) : role (place g r).2=r := role_slot _ _
private theorem every_place {t} (x : V t) : place (group x) (role x.2)=x := by
  rcases x with ⟨i,a⟩; cases a <;> rfl
private theorem distinct {t} {g h : Block t} {r s : Role} (ne : r≠s) : place g r≠place h s :=
  fun eq => ne (by simpa only [role_place] using congrArg (fun x : V t => role x.2) eq)

private def dest {t} (g : Block t) (j : Fin 3) : Block t :=
  (if j=2 then (if g.2 then rot t g.1 else (rot t).symm g.1) else g.1, !g.2)

private theorem c_adj {t} (g : Block t) (b : Bool) (x : V t) :
    (G t).Adj (C g b) x ↔ ∃ j, x=P g j := by
  rcases g with ⟨i,s⟩
  cases s <;> cases b <;> constructor
  all_goals first
    | rintro ⟨j,rfl⟩; fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    | rintro (rfl|rfl|rfl) <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

private theorem p_adj {t} (g : Block t) (j : Fin 3) (x : V t) :
    (G t).Adj (P g j) x ↔ x=C g false ∨ x=C g true ∨ x=P (dest g j) j := by
  rcases g with ⟨i,b⟩
  cases b <;> fin_cases j <;> simp [G,place,slot,dest,e0,e1,e2,or_comm,or_left_comm,or_assoc]

private theorem must_center {t} {S : Finset (V t)} (hf : Forces (G t) S) (g : Block t) :
    ∃ b, C g b∈S := by
  by_contra! h
  let X : Set (V t) := {v | ∀ b, v≠C g b}
  have hin : (S : Set (V t)) ⊆ X := fun x hx b eq => h b (eq ▸ hx)
  have st : Stable (G t) X := by
    intro x _ y xy hn b eq; subst y
    obtain ⟨j,rfl⟩ := (c_adj _ _ _).mp xy.symm
    have e : (G t).Adj (C g (!b)) (P g j) := (c_adj _ _ _).mpr ⟨_,rfl⟩
    have n : C g (!b)≠C g b := distinct (by cases b <;> simp)
    exact hn _ e.symm n (!b) rfl
  exact hf X hin st (C g false) false rfl

private theorem third : ∀ a b : Fin 3, ∃ c : Fin 3, c≠a ∧ c≠b := by decide
private def marked {t} (j : Block t → Fin 3) (g : Block t) := j (dest g (j g))=j g

/-- Stable set left by exactly one center and one port chosen in each block. -/
private def terminal {t} (b : Block t → Bool) (j : Block t → Fin 3) : Set (V t) := fun x =>
  match role x.2 with
    | .inl c => c=b (group x) ∨ marked j (group x)
    | .inr p => p=j (group x)

private theorem cmem {t} (b : Block t→Bool) (j : Block t→Fin 3) (g : Block t) (v : Bool) :
    C g v∈terminal b j ↔ v=b g ∨ marked j g := by
  change (match role (place g (.inl v)).2 with | .inl c => c=b _ ∨ marked j _ | .inr p => p=j _) ↔ _
  simp only [role_place,group_place]

private theorem pmem {t} (b : Block t→Bool) (j : Block t→Fin 3) (g : Block t) (a : Fin 3) :
    P g a∈terminal b j ↔ a=j g := by
  change (match role (place g (.inr a)).2 with | .inl c => c=b _ ∨ marked j _ | .inr p => p=j _) ↔ _
  simp only [role_place,group_place]

private theorem stable_terminal {t} (b : Block t→Bool) (j : Block t→Fin 3) :
    Stable (G t) (terminal b j) := by
  intro x
  obtain ⟨g,r,rfl⟩ : ∃ (g : Block t) (r : Role), place g r=x := ⟨_,_,every_place x⟩
  intro hx y xy hn
  rcases r with c|a
  · obtain ⟨l,rfl⟩ := (c_adj g c y).mp xy
    obtain ⟨p,hp,hl⟩ := third (j g) l
    exact (hp ((pmem _ _ _ _).mp (hn _ ((c_adj g c _).mpr ⟨p,rfl⟩) (distinct (by simpa using hl))))).elim
  · have ea := (pmem _ _ _ _).mp hx; subst a
    have bridge : (G t).Adj (P g (j g)) (P (dest g (j g)) (j g)) := (p_adj _ _ _).mpr (Or.inr (Or.inr rfl))
    have guard (v : Bool) : (G t).Adj (P g (j g)) (C g v) := ((c_adj _ _ _).mpr ⟨_,rfl⟩).symm
    rcases (p_adj _ _ _).mp xy with rfl|rfl|rfl
    · exact (cmem _ _ _ _).mpr (Or.inr ((pmem _ _ _ _).mp (hn _ bridge (distinct (by simp)))).symm)
    · exact (cmem _ _ _ _).mpr (Or.inr ((pmem _ _ _ _).mp (hn _ bridge (distinct (by simp)))).symm)
    · have h := (cmem _ _ _ _).mp (hn _ (guard (!(b g))) (distinct (by simp)))
      have e : (!(b g))≠b g := by cases b g <;> decide
      exact (pmem _ _ _ _).mpr (h.resolve_left e).symm

theorem strict_lower {t : ℕ} (S : Finset (V t)) (hf : Total (G t) S) : 4*(t+1)<S.card := by
  classical
  choose b hc using must_center hf.1
  have ports (g : Block t) : ∃ l, P g l∈S := by
    obtain ⟨x,hx,hg⟩ := hf.2 _ (hc g)
    obtain ⟨l,rfl⟩ := (c_adj _ _ _).mp hg
    exact ⟨_,hx⟩
  choose j hp using ports
  let em (v : Block t × Bool) : V t := if v.2 then C v.1 (b v.1) else P v.1 (j v.1)
  have inj : Function.Injective em := by
    rintro ⟨g,u⟩ ⟨h,v⟩ he
    cases u <;> cases v <;> simp only [em,Bool.false_eq_true,if_false,if_true] at he ⊢
    · exact Prod.ext (by simpa only [group_place] using congrArg group he) rfl
    · exact (distinct (by simp) he).elim
    · exact (distinct (by simp) he).elim
    · exact Prod.ext (by simpa only [group_place] using congrArg group he) rfl
  let U := univ.image em
  have sub : U⊆S := by
    intro y hy; obtain ⟨⟨g,v⟩,_,rfl⟩ := mem_image.mp hy
    cases v <;> first | exact hc g | exact hp g
  have card : U.card=4*(t+1) := by
    simp only [U,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  by_contra! h
  have allU : U=S := eq_of_subset_of_card_le sub (by omega)
  have inside : (S : Set (V t)) ⊆ terminal b j := by
    rw [←allU]; intro v hv
    obtain ⟨⟨g,u⟩,_,rfl⟩ := mem_image.mp hv
    cases u with
    | false => exact (pmem _ _ _ _).mpr rfl
    | true => exact (cmem _ _ _ _).mpr (Or.inl rfl)
  let g : Block t := (0,false)
  obtain ⟨p,ne,_⟩ := third (j g) (j g)
  exact ne ((pmem _ _ _ _).mp (hf.1 _ inside (stable_terminal b j) (P g p)))

private def topSeed (t : ℕ) : Finset (V t) :=
  insert (0,LX) (univ ×ˢ ({LA,RA,LP,RP} : Finset Slot))

private theorem grow {t : ℕ} {X : Set (V t)} (hs : Stable (G t) X) (v : V t)
    (a : v∈X) :
    (e1 v∈X → e2 v∈X → e0 v∈X) ∧ (e0 v∈X → e2 v∈X → e1 v∈X) ∧
    (e0 v∈X → e1 v∈X → e2 v∈X) := by
  refine ⟨?_,?_,?_⟩ <;> intro b c
  · apply hs _ a _ (Or.inl rfl)
    rintro w (rfl|rfl|rfl) ne <;> first | contradiction | assumption
  · apply hs _ a _ (Or.inr (Or.inl rfl))
    rintro w (rfl|rfl|rfl) ne <;> first | contradiction | assumption
  · apply hs _ a _ (Or.inr (Or.inr rfl))
    rintro w (rfl|rfl|rfl) ne <;> first | contradiction | assumption

private theorem top_total (t : ℕ) : Total (G t) (topSeed t) := by
  constructor
  · intro X h hs
    have la (i : I t) : (i,LA)∈X := h (by simp [topSeed])
    have ra (i : I t) : (i,RA)∈X := h (by simp [topSeed])
    have lp (i : I t) : (i,LP)∈X := h (by simp [topSeed])
    have rp (i : I t) : (i,RP)∈X := h (by simp [topSeed])
    have lb (i : I t) : (i,LB)∈X := (grow hs (i,LP) (lp i)).2.2 (la i) (rp i)
    have rb (i : I t) : (i,RB)∈X := (grow hs (i,RP) (rp i)).2.2 (ra i) (lp i)
    have col (i : I t) (lx : (i,LX)∈X) : (∀ s, (i,s)∈X) ∧ (rot t i,LX)∈X := by
      have lq : (i,LQ)∈X := (grow hs (i,LA) (la i)).2.1 (lp i) lx
      have rq : (i,RQ)∈X := (grow hs (i,LQ) lq).2.2 (lb i) (la i)
      have rx : (i,RX)∈X := (grow hs (i,RA) (ra i)).2.2 (rp i) rq
      have nx : (rot t i,LX)∈X := (grow hs (i,RX) rx).1 (rb i) (ra i)
      refine ⟨?_,nx⟩
      intro s
      cases s <;> first | assumption | exact la _ | exact lb _ | exact ra _ | exact rb _ | exact lp _ | exact rp _
    have allx (i : I t) : (i,LX)∈X := by
      rcases i with ⟨n,hs⟩
      induction n with
      | zero => exact h (by simp [topSeed])
      | succ n ih =>
        let j : I t := ⟨n,by omega⟩
        have eq : rot t j=⟨n+1,hs⟩ := by
          apply Fin.ext; rw [finRotate_apply,Fin.val_add_one_of_lt]
          change n<t; omega
        rw [←eq]; exact (col j (ih j.isLt)).2
    exact fun ⟨i,s⟩ => (col i (allx i)).1 s
  · rintro ⟨i,s⟩ h
    rcases (by simpa [topSeed] using h : (i=0 ∧ s=LX) ∨ s=LA ∨ s=RA ∨ s=LP ∨ s=RP) with h|rfl|rfl|rfl|rfl
    · obtain ⟨_,rfl⟩ := h
      exact ⟨(i,LA),by simp [topSeed],Or.inr (Or.inr rfl)⟩
    · exact ⟨(i,LP),by simp [topSeed],Or.inl rfl⟩
    · exact ⟨(i,RP),by simp [topSeed],Or.inl rfl⟩
    · exact ⟨(i,LA),by simp [topSeed],Or.inl rfl⟩
    · exact ⟨(i,RA),by simp [topSeed],Or.inl rfl⟩

theorem exact_total (t : ℕ) : tnum (G t)=4*(t+1)+1 := by
  have hc : (topSeed t).card=4*(t+1)+1 := by simp [topSeed,Nat.mul_comm]
  have hi : tnum (G t)≤4*(t+1)+1 :=
    Nat.sInf_le (s:={n | ∃ S, Total (G t) S ∧ S.card=n}) ⟨_,top_total t,hc⟩
  obtain ⟨S,hS,wS⟩ := Nat.sInf_mem (s:={n | ∃ S, Total (G t) S ∧ S.card=n}) ⟨_,_,top_total t,rfl⟩
  change S.card=tnum (G t) at wS
  have hl := strict_lower S hS
  omega

/-- On n=t+2 columns, the exact excess is n−1. Already 20 vertices suffice. -/
theorem exact_gap (t : ℕ) : (G (t+1)).Connected ∧ (G (t+1)).IsRegularOfDegree 3 ∧
    (G (t+1)).Colorable 2 ∧ (G (t+1)).CliqueFree 3 ∧ Fintype.card (V (t+1))=10*(t+2) ∧
    znum (G (t+1))=3*(t+2)+2 ∧ tnum (G (t+1))=4*(t+2)+1 ∧
    tnum (G (t+1))=znum (G (t+1))+(t+1) := by
  have hz := TwinRingExact.exact_zero t
  have ht := exact_total (t+1)
  have hcard : Fintype.card Slot=10 := by decide
  refine ⟨connected _,cubic _,bipartite _,(bipartite _).cliqueFree (by decide),?_,hz,ht,by omega⟩
  simp [V,hcard,Nat.mul_comm]

#print axioms strict_lower
#print axioms exact_total
#print axioms exact_gap
end TwinRingTotalExact
