import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-! A connected cubic bipartite family with unbounded difference between total
zero forcing and ordinary zero forcing (AutoGraphForge normalized row 1141).
Each column consists of two K₂,₃ blocks double-linked at their P and Q ports.
Their X ports single-link consecutive columns cyclically. The three functions
e0,e1,e2 are a 1-factorization, making the local forcing rules transparent. -/
namespace TwinRing
open Finset SimpleGraph
inductive Slot | LA | LB | LP | LQ | LX | RA | RB | RP | RQ | RX
  deriving DecidableEq, Inhabited
open Slot
instance : Fintype Slot := ⟨{LA,LB,LP,LQ,LX,RA,RB,RP,RQ,RX},fun x => by cases x <;> simp⟩
abbrev I (t : ℕ) := Fin (t+1)
abbrev V (t : ℕ) := I t × Slot
abbrev rot (t : ℕ) := finRotate (t+1)
def e0 {t : ℕ} : V t → V t
 | (i,LA) => (i,LP) | (i,LP) => (i,LA) | (i,LB) => (i,LQ) | (i,LQ) => (i,LB)
 | (i,RA) => (i,RP) | (i,RP) => (i,RA) | (i,RB) => (i,RQ) | (i,RQ) => (i,RB)
 | (i,RX) => (rot t i,LX) | (i,LX) => ((rot t).symm i,RX)
def e1 {t : ℕ} : V t → V t
 | (i,LA) => (i,LQ) | (i,LQ) => (i,LA) | (i,LB) => (i,LX) | (i,LX) => (i,LB)
 | (i,RA) => (i,RQ) | (i,RQ) => (i,RA) | (i,RB) => (i,RX) | (i,RX) => (i,RB)
 | (i,LP) => (i,RP) | (i,RP) => (i,LP)
def e2 {t : ℕ} : V t → V t
 | (i,LA) => (i,LX) | (i,LX) => (i,LA) | (i,LB) => (i,LP) | (i,LP) => (i,LB)
 | (i,RA) => (i,RX) | (i,RX) => (i,RA) | (i,RB) => (i,RP) | (i,RP) => (i,RB)
 | (i,LQ) => (i,RQ) | (i,RQ) => (i,LQ)

def G (t : ℕ) : SimpleGraph (V t) where
  Adj x y := y=e0 x ∨ y=e1 x ∨ y=e2 x
  symm := ⟨fun x y h => by
    rcases x with ⟨i,a⟩
    rcases h with rfl|rfl|rfl
    · left; cases a <;> simp [e0]
    · right; left; cases a <;> rfl
    · right; right; cases a <;> rfl⟩
  loopless := ⟨fun ⟨i,a⟩ => by cases a <;> simp [e0,e1,e2]⟩
instance (t : ℕ) : DecidableRel (G t).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem cubic (t : ℕ) : (G t).IsRegularOfDegree 3 := by
  intro x
  have hn : (G t).neighborFinset x={e0 x,e1 x,e2 x} := by
    ext y; rw [mem_neighborFinset]; simp only [mem_insert,mem_singleton]; rfl
  rw [←card_neighborFinset_eq_degree,hn]
  rcases x with ⟨i,a⟩; cases a <;> simp [e0,e1,e2]

private def color : Slot → Fin 2
 | LA|LB|RP|RQ|RX => 0
 | _ => 1

theorem bipartite (t : ℕ) : (G t).Colorable 2 := by
  refine ⟨Coloring.mk (fun v => color v.2) ?_⟩
  rintro ⟨i,a⟩ y (rfl|rfl|rfl) <;> cases a <;> simp [e0,e1,e2,color]

private theorem next_ind {t : ℕ} (p : I t → Prop) (hz : p 0) (hn : ∀ i, p i → p (rot t i)) : ∀ i, p i := by
  rintro ⟨n,hs⟩
  induction n with
  | zero => exact hz
  | succ n ih =>
    let j : I t := ⟨n,by omega⟩
    have e : rot t j=⟨n+1,hs⟩ := by
      apply Fin.ext; rw [finRotate_apply,Fin.val_add_one_of_lt]
      change n<t; omega
    rw [←e]; exact hn j (ih j.isLt)

private theorem loc_reach {t : ℕ} (i : I t) : ∀ a : Slot, (G t).Reachable (i,LA) (i,a) := by
  let R (a : Slot) := (G t).Reachable (i,LA) (i,a)
  have f0 {x y : Slot} (hx : R x) (h : e0 (i,x)=(i,y)) : R y :=
    hx.trans (SimpleGraph.Adj.reachable (Or.inl h.symm : (G t).Adj (i,x) (i,y)))
  have f1 {x y : Slot} (hx : R x) (h : e1 (i,x)=(i,y)) : R y :=
    hx.trans (SimpleGraph.Adj.reachable (Or.inr (Or.inl h.symm) : (G t).Adj (i,x) (i,y)))
  have f2 {x y : Slot} (hx : R x) (h : e2 (i,x)=(i,y)) : R y :=
    hx.trans (SimpleGraph.Adj.reachable (Or.inr (Or.inr h.symm) : (G t).Adj (i,x) (i,y)))
  have la : R LA := .rfl
  have lp : R LP := f0 la rfl
  have lq : R LQ := f1 la rfl
  have lx : R LX := f2 la rfl
  have lb : R LB := f2 lp rfl
  have rp : R RP := f1 lp rfl
  have ra : R RA := f0 rp rfl
  have rb : R RB := f2 rp rfl
  have rq : R RQ := f1 ra rfl
  have rx : R RX := f2 ra rfl
  intro a; change R a; cases a <;> assumption

theorem connected (t : ℕ) : (G t).Connected := by
  have hc : ∀ i, (G t).Reachable (0,LA) (i,LA) := by
    apply next_ind (fun i => (G t).Reachable (0,LA) (i,LA)) .rfl
    intro i hi
    have he : (G t).Adj (i,RX) (rot t i,LX) := Or.inl rfl
    exact ((hi.trans (loc_reach i RX)).trans he.reachable).trans (loc_reach _ LX).symm
  have r (x : V t) := (hc x.1).trans (loc_reach x.1 x.2)
  exact ⟨fun x y => (r x).symm.trans (r y)⟩

def Stable {W : Type*} (H : SimpleGraph W) (X : Set W) : Prop :=
  ∀ a∈X, ∀ b, H.Adj a b → (∀ c, H.Adj a c → c≠b → c∈X) → b∈X
def Forces {W : Type*} (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∀ X : Set W, (S : Set W) ⊆ X → Stable H X → ∀ v, v∈X
def Total {W : Type*} (H : SimpleGraph W) (S : Finset W) : Prop :=
  Forces H S ∧ ∀ x∈S, ∃ y∈S, H.Adj x y
noncomputable def znum {W : Type*} (H : SimpleGraph W) := sInf {n | ∃ S : Finset W, Forces H S ∧ S.card=n}
noncomputable def tnum {W : Type*} (H : SimpleGraph W) := sInf {n | ∃ S : Finset W, Total H S ∧ S.card=n}

private theorem force0 {t : ℕ} {X : Set (V t)} (hs : Stable (G t) X) (v : V t)
    (a : v∈X) (b : e1 v∈X) (c : e2 v∈X) : e0 v∈X := by
  apply hs _ a _ (Or.inl rfl)
  rintro w (rfl|rfl|rfl) ne
  · contradiction
  · exact b
  · exact c
private theorem force1 {t : ℕ} {X : Set (V t)} (hs : Stable (G t) X) (v : V t)
    (a : v∈X) (b : e0 v∈X) (c : e2 v∈X) : e1 v∈X := by
  apply hs _ a _ (Or.inr (Or.inl rfl))
  rintro w (rfl|rfl|rfl) ne
  · exact b
  · contradiction
  · exact c
private theorem force2 {t : ℕ} {X : Set (V t)} (hs : Stable (G t) X) (v : V t)
    (a : v∈X) (b : e0 v∈X) (c : e1 v∈X) : e2 v∈X := by
  apply hs _ a _ (Or.inr (Or.inr rfl))
  rintro w (rfl|rfl|rfl) ne
  · exact b
  · exact c
  · contradiction

private def seed (t : ℕ) : Finset (V t) := (univ ×ˢ {LA,RA,LP}) ∪ {(0,LB),(0,LX)}

theorem small_forcing (t : ℕ) : znum (G t)≤3*(t+1)+2 := by
  have hf : Forces (G t) (seed t) := by
    intro X hh hs
    have la (i : I t) : (i,LA)∈X := hh (by simp [seed])
    have ra (i : I t) : (i,RA)∈X := hh (by simp [seed])
    have lp (i : I t) : (i,LP)∈X := hh (by simp [seed])
    have col (i : I t) (lb : (i,LB)∈X) (lx : (i,LX)∈X) :
        (∀ a, (i,a)∈X) ∧ (rot t i,LB)∈X ∧ (rot t i,LX)∈X := by
      have lq : (i,LQ)∈X := force1 hs (i,LA) (la i) (lp i) lx
      have rp : (i,RP)∈X := force1 hs (i,LP) (lp i) (la i) lb
      have rq : (i,RQ)∈X := force2 hs (i,LQ) lq lb (la i)
      have rb : (i,RB)∈X := force2 hs (i,RP) rp (ra i) (lp i)
      have rx : (i,RX)∈X := force2 hs (i,RA) (ra i) rp rq
      have nx : (rot t i,LX)∈X := force0 hs (i,RX) rx rb (ra i)
      have nb : (rot t i,LB)∈X := force1 hs (rot t i,LX) nx (by simpa [e0] using rx) (la _)
      refine ⟨?_,nb,nx⟩
      intro a; cases a <;> first | assumption | exact la _ | exact ra _ | exact lp _
    have allc : ∀ i, (i,LB)∈X ∧ (i,LX)∈X := by
      apply next_ind (fun i : I t => (i,LB)∈X ∧ (i,LX)∈X) ⟨hh (by simp [seed]),hh (by simp [seed])⟩
      exact fun i h => (col i h.1 h.2).2
    exact fun ⟨i,a⟩ => (col i (allc i).1 (allc i).2).1 a
  have sc := card_union_le (univ ×ˢ ({LA,RA,LP} : Finset Slot)) ({(0,LB),(0,LX)} : Finset (V t))
  have sl : (seed t).card≤3*(t+1)+2 := by simp [seed,Nat.mul_comm]
  exact (Nat.sInf_le (s:={n | ∃ S, Forces (G t) S ∧ S.card=n}) ⟨_,hf,rfl⟩).trans sl

/-- If two vertices have the same neighbors, at least one must be seeded.
Otherwise their complement is already closed under forcing. -/
private theorem twin_hit {W : Type*} (H : SimpleGraph W) (S : Finset W) (hs : Forces H S)
    (a b : W) (ne : a≠b) (eq : ∀ x, H.Adj a x ↔ H.Adj b x) : a∈S ∨ b∈S := by
  by_contra! h
  let X : Set W := {x | x≠a ∧ x≠b}
  have hin : (S : Set W) ⊆ X := fun x hx => ⟨fun e => h.1 (e ▸ hx), fun e => h.2 (e ▸ hx)⟩
  have stable : Stable H X := by
    intro x _ y hy hu
    constructor
    · rintro rfl
      exact (hu b ((eq x).mp hy.symm).symm ne.symm).2 rfl
    · rintro rfl
      exact (hu a ((eq x).mpr hy.symm).symm ne).1 rfl
  exact (hs X hin stable a).1 rfl

private theorem left_hit {t : ℕ} (S : Finset (V t)) (hf : Forces (G t) S) (i : I t) :
    (i,LA)∈S ∨ (i,LB)∈S := by
  apply twin_hit _ _ hf _ _ (by simp)
  intro x; simp [G,e0,e1,e2,or_comm,or_left_comm]
private theorem right_hit {t : ℕ} (S : Finset (V t)) (hf : Forces (G t) S) (i : I t) :
    (i,RA)∈S ∨ (i,RB)∈S := by
  apply twin_hit _ _ hf _ _ (by simp)
  intro x; simp [G,e0,e1,e2,or_comm,or_left_comm]

private def fiber {t : ℕ} (S : Finset (V t)) (i : I t) := univ.filter (fun a : Slot => (i,a)∈S)
private theorem sum_fibers {t : ℕ} (S : Finset (V t)) : ∑ i, (fiber S i).card=S.card := by
  calc _ = ∑ i : I t, ∑ a : Slot, if (i,a)∈S then 1 else 0 := by simp only [fiber,sum_boole,Nat.cast_id]
       _ = ∑ v : V t, if v∈S then 1 else 0 := (Fintype.sum_prod_type (fun v : V t => if v∈S then (1:ℕ) else 0)).symm
       _ = _ := by simp

private theorem fiber_bound {t : ℕ} (S : Finset (V t)) (ht : Total (G t) S) (i : I t) :
    4≤(fiber S i).card := by
  let U := fiber S i
  have mem (a : Slot) : a∈U ↔ (i,a)∈S := by simp [U,fiber]
  obtain ⟨a,ha,haU⟩ : ∃ a : Slot, (a=LA ∨ a=LB) ∧ (i,a)∈S := by
    rcases left_hit S ht.1 i with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨b,hb,hbU⟩ : ∃ b : Slot, (b=RA ∨ b=RB) ∧ (i,b)∈S := by
    rcases right_hit S ht.1 i with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨p,hp,ap⟩ := ht.2 (i,a) haU
  obtain ⟨q,hq,bq⟩ := ht.2 (i,b) hbU
  have pp : p=(i,LP) ∨ p=(i,LQ) ∨ p=(i,LX) := by
    rcases ha with rfl|rfl <;> simpa [G,e0,e1,e2,or_left_comm,or_comm] using ap
  have qq : q=(i,RP) ∨ q=(i,RQ) ∨ q=(i,RX) := by
    rcases hb with rfl|rfl <;> simpa [G,e0,e1,e2,or_left_comm,or_comm] using bq
  have ph : (i,p.2)∈S := by have hi : p.1=i := by rcases pp with rfl|rfl|rfl <;> rfl
                            simpa only [←hi,Prod.mk.eta] using hp
  have qh : (i,q.2)∈S := by have hi : q.1=i := by rcases qq with rfl|rfl|rfl <;> rfl
                            simpa only [←hi,Prod.mk.eta] using hq
  have sub : ({a,b,p.2,q.2} : Finset Slot)⊆U := by
    intro v hv; rcases (by simpa using hv : v=a ∨ v=b ∨ v=p.2 ∨ v=q.2) with rfl|rfl|rfl|rfl
    · exact (mem _).mpr haU
    · exact (mem _).mpr hbU
    · exact (mem _).mpr ph
    · exact (mem _).mpr qh
  have c4 : ({a,b,p.2,q.2} : Finset Slot).card=4 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases pp with rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;> rfl
  exact c4 ▸ card_le_card sub

theorem large_total (t : ℕ) : 4*(t+1)≤tnum (G t) := by
  have hu : Total (G t) univ :=
    ⟨fun _ h _ v => h (mem_univ v),fun v _ => ⟨e0 v,mem_univ _,Or.inl rfl⟩⟩
  obtain ⟨S,hS,eq⟩ := Nat.sInf_mem (s:={n | ∃ S, Total (G t) S ∧ S.card=n}) ⟨_,_,hu,rfl⟩
  change S.card=tnum (G t) at eq
  have h := sum_le_sum (s:=(univ : Finset (I t))) (fun i _ => fiber_bound S hS i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sum_fibers,eq] at h
  omega

theorem normalized_1141 (k : ℕ) : (G (k+2)).Connected ∧ (G (k+2)).IsRegularOfDegree 3 ∧
    (G (k+2)).CliqueFree 3 ∧ (G (k+2)).Colorable 2 ∧ znum (G (k+2))+k+1≤tnum (G (k+2)) := by
  have hu := small_forcing (k+2)
  have hl := large_total (k+2)
  exact ⟨connected _,cubic _,(bipartite _).cliqueFree (by decide),bipartite _,by omega⟩

#print axioms connected
#print axioms small_forcing
#print axioms large_total
#print axioms normalized_1141
end TwinRing
