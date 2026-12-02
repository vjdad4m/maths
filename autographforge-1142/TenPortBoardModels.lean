import TenPortBoardInputs

/-! Interpret a normalized Boolean word and its exact relabelings. -/
namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def portEdge (m : Profile) (a b : V) : Prop :=
  (a=8 ∧ inPort m 0 b) ∨ (b=8 ∧ inPort m 0 a) ∨
  (a=9 ∧ inPort m 1 b) ∨ (b=9 ∧ inPort m 1 a)
instance (m : Profile) (a b : V) : Decidable (portEdge m a b) := by unfold portEdge; infer_instance

private theorem atom_symm : ∀ a b : V,atom a b=atom b a := by decide
private theorem port_comm (m : Profile) : ∀ a b : V,portEdge m a b↔portEdge m b a := by
  fin_cases m <;> decide
private theorem port_loop (m : Profile) : ∀ a : V,¬portEdge m a a := by
  fin_cases m <;> decide
private theorem port8_match (m : Profile) : ∀ a : V,
    portEdge m 8 a ↔ a=(targets8 m).1∨a=(targets8 m).2 := by fin_cases m <;> decide
private theorem port9_match (m : Profile) : ∀ a : V,
    portEdge m 9 a ↔ a=(targets9 m).1∨a=(targets9 m).2 := by fin_cases m <;> decide

def boardBit (m : Profile) (w : ℕ) (a b : V) : Bool :=
  if Inner a ∧ Inner b then (decide (a≠b) && w.testBit (atom a b).val) else decide (portEdge m a b)

def board (m : Profile) (w : ℕ) : SimpleGraph V where
  Adj a b := boardBit m w a b=true
  symm := ⟨by
    intro a b h
    simpa only [boardBit,and_comm,atom_symm b a,ne_comm,decide_eq_decide.mpr (port_comm m b a)] using h⟩
  loopless := ⟨by intro a h; by_cases t : Inner a <;> simp [boardBit,t,port_loop m a] at h⟩

instance (m : Profile) (w : ℕ) : DecidableRel (board m w).Adj :=
  fun a b => inferInstanceAs (Decidable (boardBit m w a b=true))

private theorem board_layout (m : Profile) (w : ℕ) : Layout (board m w) m := by
  constructor
  · intro a
    change boardBit m w 8 a = true ↔ _
    simp [boardBit,show ¬Inner 8 by decide,port8_match]
  · intro a
    change boardBit m w 9 a = true ↔ _
    simp [boardBit,show ¬Inner 9 by decide,port9_match]

theorem anchored_flags_eq (H : SimpleGraph V) [DecidableRel H.Adj] (m : Profile) (w : ℕ)
    (lay : Layout H m) (matchFlags : flags H=wordFlags w) : H=board m w := by
  let G := board m w
  have gl := board_layout m w
  have port8 (a : V) : H.Adj 8 a↔G.Adj 8 a := (lay.1 a).trans (gl.1 a).symm
  have port9 (a : V) : H.Adj 9 a↔G.Adj 9 a := (lay.2 a).trans (gl.2 a).symm
  have core (a b : V) (ha : Inner a) (hb : Inner b) (lt : a.val<b.val) : H.Adj a b↔G.Adj a b := by
    unfold flags wordFlags at matchFlags
    have E := (List.map_inj_left.mp matchFlags) (atom a b) (List.mem_finRange _)
    have e : decide (H.Adj a b)=w.testBit (atom a b).val := by
      simpa only [assignment,atom_pair a b ha hb lt] using E
    have ne : a≠b := fun h=>by simp [h] at lt
    change H.Adj a b ↔ boardBit m w a b=true
    rw [show boardBit m w a b=w.testBit (atom a b).val by simp [boardBit,ha,hb,ne],←e,decide_eq_true_eq]
  ext a b
  change H.Adj a b↔G.Adj a b
  by_cases ha : Inner a
  · by_cases hb : Inner b
    · rcases lt_trichotomy a.val b.val with l|e|r
      · exact core a b ha hb l
      · obtain rfl : a=b := Fin.ext e
        simp
      · rw [H.adj_comm,G.adj_comm]
        exact core b a hb ha r
    · rw [H.adj_comm,G.adj_comm]
      have i : b=8∨b=9 := by
        have iv : b.val=8∨b.val=9 := by unfold Inner at hb; have all := b.isLt; omega
        exact iv.imp (fun e=>Fin.ext e) (fun e=>Fin.ext e)
      rcases i with rfl|rfl
      · exact port8 a
      · exact port9 a
  · have i : a=8∨a=9 := by
        have iv : a.val=8∨a.val=9 := by unfold Inner at ha; have all := a.isLt; omega
        exact iv.imp (fun e=>Fin.ext e) (fun e=>Fin.ext e)
    rcases i with rfl|rfl
    · exact port8 b
    · exact port9 b

abbrev Model := Fin 28
private def repMasks : Model → V → ℕ := ![![322,641,88,164,164,88,37,26,513,258],![304,704,56,196,69,133,26,42,513,258],![304,704,88,164,133,73,38,26,513,258],![304,704,112,208,13,133,14,42,513,258],![416,704,152,100,100,25,26,7,513,258],![832,896,88,164,164,88,37,26,3,3],![776,304,704,81,138,194,44,52,3,5],![784,416,704,176,73,74,52,14,3,5],![784,416,704,224,97,26,28,14,3,5],![800,324,642,224,224,25,26,28,3,5],![800,304,704,224,194,11,28,28,3,5],![268,304,577,641,194,194,52,56,3,12],![276,296,577,642,97,146,148,104,3,12],![276,296,577,642,161,82,164,88,3,12],![276,296,577,642,193,194,52,56,3,12],![276,400,545,704,67,196,56,42,3,12],![276,416,545,704,193,70,56,26,3,12],![276,448,545,704,97,148,26,42,3,12],![292,304,641,704,194,67,56,28,3,12],![292,352,641,704,224,19,26,28,3,12],![324,416,545,704,224,22,25,26,3,12],![388,304,545,704,194,70,56,25,3,12],![304,304,704,704,67,131,28,44,3,12],![304,336,672,704,131,69,42,28,3,12],![304,400,672,704,67,69,56,14,3,12],![304,448,560,704,69,133,26,42,3,12],![336,416,560,704,133,70,41,26,3,12],![400,352,672,704,97,22,26,13,3,12]]

private def repBit (m : Model) (a b : V) : Bool := (repMasks m a).testBit b.val

def rep (m : Model) : SimpleGraph V where
  Adj a b := repBit m a b=true
  symm := ⟨by have e : ∀ a b,repBit m a b=repBit m b a := by fin_cases m <;> decide
              intro a b h; exact e a b ▸ h⟩
  loopless := ⟨by have e : ∀ a,repBit m a a=false := by fin_cases m <;> decide
                  intro a h; rw [e a] at h; contradiction⟩

instance (m : Model) : DecidableRel (rep m).Adj :=
  fun a b => inferInstanceAs (Decidable (repBit m a b=true))

theorem verifiedIso (m : Profile) (w : ℕ) (r : Model) (P : V→V)
    (hi : Function.Injective P) (hc : ∀ a b, (rep r).Adj (P a) (P b) ↔ (board m w).Adj a b) :
    Nonempty (board m w ≃g rep r) :=
  ⟨{toEquiv := Equiv.ofBijective P ⟨hi,Finite.surjective_of_injective hi⟩,
    map_rel_iff' := hc _ _}⟩

#print axioms anchored_flags_eq
end CubicAttachment.TenTwoExit
