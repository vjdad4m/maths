import CubicGraft
import PowerBurn

/-! Any nonport twin pair in an attachment kit requires a seed in each copy. -/
namespace CubicAttachment.GraftForts
open Finset SimpleGraph Graft PowerBurn
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
abbrev T (k : ℕ) := Unit⊕Twig k
abbrev V (K : Kit) (k : ℕ) := VT K K k

structure Twin (K : Kit) where
  a : Fin K.size
  b : Fin K.size
  ne : a≠b
  noA : a≠K.port
  noB : b≠K.port
  same : ∀ u,K.A u a ↔ K.A u b

variable {K : Kit} (W : Twin K)
variable {k : ℕ}

def label : V K k→Option (T k)
  | .inl _ => none
  | .inr (.inl _) => some (.inl ())
  | .inr (.inr (j,_)) => some (.inr j)

def branch (b : T k) (v : Fin K.size) : V K k :=
  match b with
  | .inl _ => largeV K K v
  | .inr j => twigV K K j v

private theorem twin_adj (b : T k) (u : V K k) :
    (net K K k).Adj u (branch b W.a) ↔ (net K K k).Adj u (branch b W.b) := by
  rcases b with ⟨⟩|j <;> rcases u with u|(u|⟨t,u⟩)
  · change (u=pathSupport 0 ∧ W.a=K.port) ↔ (u=pathSupport 0 ∧ W.b=K.port)
    simp [W.noA,W.noB]
  · exact W.same _
  · exact Iff.rfl
  · change (u=supportOf j ∧ W.a=K.port) ↔ (u=supportOf j ∧ W.b=K.port)
    simp [W.noA,W.noB]
  · exact Iff.rfl
  · exact and_congr_right (fun _=>W.same u)

private theorem local_twin (b : T k) (u : V K k)
    (h : (net K K k).Adj u (branch b W.a)) : label u=some b := by
  rcases b with ⟨⟩|j <;> rcases u with u|(u|⟨t,u⟩)
  · exact (W.noA h.2).elim
  · rfl
  · exact False.elim h
  · exact (W.noA h.2).elim
  · exact False.elim h
  · have eq : t=j := h.1
    subst t
    rfl

private theorem distinct (b : T k) : branch b W.a≠branch b W.b := by
  rcases b with ⟨⟩|j
  · intro h
    exact W.ne (Sum.inl.inj (Sum.inr.inj h))
  · intro h
    exact W.ne (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h)))

theorem fort (S : Finset (V K k)) (b : T k)
    (miss : ∀ x∈S,label x≠some b) :
    ∀ t,¬Observed (net K K k) S t (branch b W.a) ∧ ¬Observed (net K K k) S t (branch b W.b) := by
  intro t
  induction t with
  | zero =>
    have id (a : Fin K.size) : label (branch b a)=some b := by rcases b with ⟨⟩|j <;> rfl
    constructor
    · rintro (e|⟨x,xe,a⟩)
      · exact miss _ e (id _)
      · exact miss x xe (local_twin W b x a)
    · rintro (e|⟨x,xe,a⟩)
      · exact miss _ e (id _)
      · exact miss x xe (local_twin W b x ((twin_adj W b x).mpr a))
  | succ t ih =>
    constructor
    · rintro (e|⟨x,_,a,u⟩)
      · exact ih.1 e
      · exact (distinct W b).symm (u (branch b W.b) ((twin_adj W b x).mp a) ih.2)
    · rintro (e|⟨x,_,a,u⟩)
      · exact ih.2 e
      · exact distinct W b (u (branch b W.a) ((twin_adj W b x).mpr a) ih.1)

include W in
theorem power_lower {S : Finset (V K k)} (hp : PowerDominates (net K K k) S) :
    3*k+3≤S.card := by
  have hits (b : T k) : ∃ v : S,label v.val=some b := by
    by_contra! h
    have miss : ∀ x∈S,label x≠some b := fun u he=>h ⟨u,he⟩
    obtain ⟨t,ht⟩ := hp (branch b W.a)
    exact (fort W S b miss t).1 ht
  choose f hf using hits
  have inj : Function.Injective f := by
    intro a b e
    exact Option.some.inj ((hf a).symm.trans (e ▸ hf b))
  have C := Fintype.card_le_of_injective f inj
  simpa [T,Twig,Fintype.card_coe,Nat.mul_comm,show k+2*k+3=3*k+3 by omega,
    show 1+(2+(k+k*2))=3*k+3 by omega,Nat.add_assoc] using C

noncomputable def power (K : Kit) (k : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset (V K k),S.card=n ∧ PowerDominates (net K K k) S}
include W in
theorem power_bound (k : ℕ) : 3*k+3≤power K k := by
  have P : PowerDominates (net K K k) (univ : Finset (V K k)) := fun v=>⟨0,Or.inl (mem_univ _)⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:={n | ∃ S : Finset (V K k),S.card=n ∧ PowerDominates (net K K k) S})
    ⟨_,univ,card_univ,P⟩
  change S.card=power K k at hs
  exact hs ▸ power_lower W h

#print axioms power_bound
end CubicAttachment.GraftForts
