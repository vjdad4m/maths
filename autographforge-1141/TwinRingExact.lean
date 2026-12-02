import TwinRing
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-! A binary parity-code certificate for minimum ordinary zero forcing.
On every n-column ring (n≥2) the code has 3n+2 free binary coordinates.
Forcing implies unique recovery of its codeword from the seeded coordinates. -/
namespace TwinRingExact
open Finset SimpleGraph TwinRing TwinRing.Slot
abbrev B (t : ℕ) := I (t+1)
private def kind {t : ℕ} (i : B t) : Fin 3 :=
  if i=Fin.last (t+1) then 1 else if i.val%2=0 then 0 else 2

private theorem next_kind {t : ℕ} (i : B t) : kind i≠kind (rot (t+1) i) := by
  by_cases h : i=Fin.last (t+1)
  · subst i
    have ne : (0 : B t)≠Fin.last (t+1) := by intro e; have := congrArg Fin.val e; simp at this
    simp [kind,ne]
  · have v := coe_finRotate_of_ne_last h
    by_cases h' : rot (t+1) i=Fin.last (t+1)
    · simp [kind,h,h']; split <;> decide
    · simp only [kind,h,h',if_false,v]
      by_cases h0 : i.val%2=0
      · have ho : (i.val+1)%2≠0 := by omega
        simp [h0,ho]
      · have ho : (i.val+1)%2=0 := by omega
        simp [h0,ho]

private def coeff (c : Fin 3) (a b : Bool) : Bool :=
  if c=0 then a else if c=1 then b else a ^^ b

private theorem recurrence : ∀ i j k : Fin 3, i≠j → j≠k → ∀ a b : Bool,
    (coeff i a b ^^ coeff k a b)=(if i=k then false else coeff j a b) := by decide

private def diag {t : ℕ} (x : V (t+1)) : Bool :=
  match x.2 with
  | LP|LQ|RP|RQ => true
  | RX => decide (kind ((rot _).symm x.1)≠kind (rot _ x.1))
  | _ => false

private def Satisfies {t : ℕ} (f : V (t+1) → Bool) : Prop :=
  ∀ v, ((f (e0 v) ^^ f (e1 v)) ^^ f (e2 v))=(if diag v then f v else false)

abbrev Message (t : ℕ) := ((B t × Fin 3) ⊕ Bool) → Bool

private def wave {t : ℕ} (m : Message t) (i : B t) := coeff (kind i) (m (.inr false)) (m (.inr true))
private def code {t : ℕ} (m : Message t) : V (t+1) → Bool := fun (i,s) =>
  let x := wave m i
  let y := wave m ((rot _).symm i)
  let a := m (.inl (i,0)); let b := m (.inl (i,1)); let c := m (.inl (i,2))
  match s with
    | LA => a | LB => a ^^ y | LP => c | LQ => c ^^ x | LX => x
    | RA => b | RB => b ^^ y | RP => c ^^ y | RQ => (c ^^ y) ^^ x | RX => x

private theorem check_code {t : ℕ} (m : Message t) : Satisfies (code m) := by
  rintro ⟨i,s⟩
  have ha : kind ((rot _).symm i)≠kind i := by
    simpa only [Equiv.apply_symm_apply] using next_kind ((rot _).symm i)
  have hr := recurrence _ _ _ ha (next_kind i) (m (.inr false)) (m (.inr true))
  change (wave m ((rot _).symm i) ^^ wave m (rot _ i))=
    (if kind ((rot _).symm i)=kind (rot _ i) then false else wave m i) at hr
  cases s <;> simp only [code,e0,e1,e2,diag,Bool.false_eq_true,if_false,if_true]
  all_goals first
    | solve | simp [Bool.xor_comm,Bool.xor_left_comm]
    | skip
  all_goals
    generalize m (.inl (i,(0 : Fin 3)))=a
    generalize m (.inl (i,(1 : Fin 3)))=b
    generalize m (.inl (i,(2 : Fin 3)))=c
    generalize wave m ((rot _).symm i)=y at *
    generalize wave m (rot _ i)=z at *
    generalize wave m i=x at *
    by_cases e : kind ((rot _).symm i)=kind (rot _ i) <;> simp [*] at * <;>
      cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> simp_all

private theorem injective_code (t : ℕ) : Function.Injective (@code t) := by
  intro m n e
  funext u
  rcases u with ⟨i,j⟩|b
  · fin_cases j
    · exact congrFun e (i,LA)
    · exact congrFun e (i,RA)
    · exact congrFun e (i,LP)
  · cases b with
    | false =>
      have ne : (0 : B t)≠Fin.last (t+1) := by intro eq; have := congrArg Fin.val eq; simp at this
      simpa [code,wave,kind,coeff,ne] using congrFun e (0,LX)
    | true => simpa [code,wave,kind,coeff] using congrFun e (Fin.last (t+1),LX)

private theorem cancel0 : ∀ a a' b c : Bool, ((a ^^ b) ^^ c)=((a' ^^ b) ^^ c) → a=a' := by decide
private theorem cancel1 : ∀ a b b' c : Bool, ((a ^^ b) ^^ c)=((a ^^ b') ^^ c) → b=b' := by decide
private theorem cancel2 : ∀ a b c c' : Bool, ((a ^^ b) ^^ c)=((a ^^ b) ^^ c') → c=c' := by decide

private theorem unique_on_forcing {t : ℕ} {f g : V (t+1) → Bool} (hf : Satisfies f)
    (hg : Satisfies g) {S : Finset (V (t+1))} (hs : Forces (G (t+1)) S)
    (same : ∀ x∈S, f x=g x) : f=g := by
  let X : Set (V (t+1)) := {x | f x=g x}
  have stable : Stable (G (t+1)) X := by
    intro x hx y xy hn
    have eq : ((f (e0 x) ^^ f (e1 x)) ^^ f (e2 x))=((g (e0 x) ^^ g (e1 x)) ^^ g (e2 x)) :=
      (hf x).trans ((congrArg (fun b => if diag x then b else false) hx).trans (hg x).symm)
    have h01 : e0 x≠e1 x := by rcases x with ⟨i,s⟩; cases s <;> simp [e0,e1]
    have h02 : e0 x≠e2 x := by rcases x with ⟨i,s⟩; cases s <;> simp [e0,e2]
    have h12 : e1 x≠e2 x := by rcases x with ⟨i,s⟩; cases s <;> simp [e1,e2]
    rcases xy with rfl|rfl|rfl
    · rw [show f (e1 x)=g (e1 x) from hn _ (Or.inr (Or.inl rfl)) h01.symm,
          show f (e2 x)=g (e2 x) from hn _ (Or.inr (Or.inr rfl)) h02.symm] at eq
      exact cancel0 _ _ _ _ eq
    · rw [show f (e0 x)=g (e0 x) from hn _ (Or.inl rfl) h01,
          show f (e2 x)=g (e2 x) from hn _ (Or.inr (Or.inr rfl)) h12.symm] at eq
      exact cancel1 _ _ _ _ eq
    · rw [show f (e0 x)=g (e0 x) from hn _ (Or.inl rfl) h02,
          show f (e1 x)=g (e1 x) from hn _ (Or.inr (Or.inl rfl)) h12] at eq
      exact cancel2 _ _ _ _ eq
  exact funext (hs X (fun x hx => same x hx) stable)

theorem exact_zero (t : ℕ) : znum (G (t+1))=3*(t+2)+2 := by
  have hu : Forces (G (t+1)) univ := fun _ h _ v => h (mem_univ v)
  obtain ⟨S,hS,wS⟩ := Nat.sInf_mem (s:={n | ∃ S, Forces (G (t+1)) S ∧ S.card=n}) ⟨_,_,hu,rfl⟩
  change S.card=znum (G (t+1)) at wS
  let get (m : Message t) : S → Bool := fun x => code m x.val
  have inj : Function.Injective get := by
    intro a b eq
    exact injective_code t (unique_on_forcing (check_code a) (check_code b) hS
      (fun x hx => congrFun eq ⟨x,hx⟩))
  have sz := Fintype.card_le_of_injective get inj
  simp only [Message,Fintype.card_fun,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,wS] at sz
  have lb := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp sz
  have ub := small_forcing (t+1)
  omega

#print axioms exact_zero
end TwinRingExact
