import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! A genuinely greedy Havel–Hakimi replay for the constant cubic sequence.
Each deleted entry and all selected entries are largest eligible entries. -/
namespace CubicResidue
open Multiset

def Step (D E : Multiset ℕ) : Prop :=
  ∃ (d : ℕ) (K T : Multiset ℕ),
    0<d ∧ D=K+cons d T ∧ T.card=d ∧
    (∀ x∈T, 0<x ∧ x≤d) ∧ (∀ x∈K, x≤d ∧ ∀ y∈T, x≤y) ∧
    E=K+T.map (fun x=>x-1)

inductive Replay : Multiset ℕ → ℕ → Prop
  | done (D : Multiset ℕ) : (∀ x∈D,x=0) → Replay D D.card
  | step {D E : Multiset ℕ} {r : ℕ} : Step D E → Replay E r → Replay D r

private theorem strip_degree {d k r : ℕ} {K : Multiset ℕ} (hd : 0<d)
    (hK : ∀ x∈K, x≤d) (next : Replay (K+replicate (d*k) (d-1)) r) :
    Replay (K+replicate ((d+1)*k) d) r := by
  induction k generalizing K with
  | zero => simpa only [Nat.mul_zero,replicate_zero,add_zero] using next
  | succ k ih =>
    let U := K+replicate ((d+1)*k) d
    have hu : ∀ x∈U,x≤d := by
      intro x hx
      rcases mem_add.mp hx with hk|hr
      · exact hK _ hk
      · exact (eq_of_mem_replicate hr).le
    have hm : K+replicate ((d+1)*(k+1)) d = U+cons d (replicate d d) := by
      simp only [U,Nat.mul_succ,replicate_add,add_assoc,replicate_succ]
    have H : Step (K+replicate ((d+1)*(k+1)) d) (U+replicate d (d-1)) := by
      refine ⟨d,U,replicate d d,hd,hm,by simp,?_,?_,?_⟩
      · intro x hx
        have h := eq_of_mem_replicate hx
        exact ⟨h.symm ▸ hd,h.le⟩
      · intro x hx
        exact ⟨hu _ hx,fun y hy=>(eq_of_mem_replicate hy).symm ▸ hu _ hx⟩
      · simp
    apply Replay.step H
    have he : U+replicate d (d-1) = (K+replicate d (d-1))+replicate ((d+1)*k) d := by
      unfold U
      ac_rfl
    rw [he]
    apply ih
    · intro x hx
      rcases mem_add.mp hx with hk|hr
      · exact hK _ hk
      · have := eq_of_mem_replicate hr
        omega
    · have hh : K+replicate d (d-1)+replicate (d*k) (d-1) = K+replicate (d*(k+1)) (d-1) := by
        rw [add_assoc,← replicate_add,Nat.mul_succ,add_comm d]
      exact hh.symm ▸ next

theorem cubic_replay (k : ℕ) : Replay (replicate (4*k) 3) k := by
  have z : Replay (replicate k 0) k := by
    simpa only [card_replicate] using Replay.done (replicate k 0) (fun _ h => eq_of_mem_replicate h)
  have apply_strip (d : ℕ) (hd : 0<d) (h : Replay (replicate (d*k) (d-1)) k) :
      Replay (replicate ((d+1)*k) d) k := by
    have H := strip_degree (k:=k) (r:=k) (K:=0) hd (fun x hx=>(by simpa using (notMem_zero x hx).elim))
    simpa only [zero_add] using H (by simpa only [zero_add] using h)
  exact apply_strip 3 (by decide) (apply_strip 2 (by decide)
    (apply_strip 1 (by decide) (by simpa using z)))

theorem degrees_of_cubic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, G.degree v=3) (k : ℕ) (hk : Fintype.card V=4*k) :
    Replay ((Finset.univ : Finset V).val.map (fun v => G.degree v)) k := by
  simpa only [h,Multiset.map_const',Finset.card_val,Finset.card_univ,hk] using cubic_replay k

private theorem same_selected {K T U W : Multiset ℕ}
    (h : K+T=U+W) (hc : T.card=W.card)
    (ht : ∀ a∈K,∀ b∈T,a≤b) (hw : ∀ a∈U,∀ b∈W,a≤b) : T=W := by
  by_contra hn
  have K₁ : ¬T≤W := fun e => hn (eq_of_le_of_card_le e hc.ge)
  have K₂ : ¬W≤T := fun e => hn (eq_of_le_of_card_le e hc.le).symm
  rw [le_iff_count] at K₁ K₂
  push Not at K₁ K₂
  obtain ⟨x,hx⟩ := K₁
  obtain ⟨y,hy⟩ := K₂
  have hxc := congrArg (count x) h
  have hyc := congrArg (count y) h
  simp only [count_add] at hxc hyc
  have tx : x∈T := count_pos.mp (by omega)
  have ux : x∈U := count_pos.mp (by omega)
  have wy : y∈W := count_pos.mp (by omega)
  have ky : y∈K := count_pos.mp (by omega)
  have eq : x=y := le_antisymm (hw x ux y wy) (ht y ky x tx)
  rw [eq] at hx
  omega

theorem step_unique {D E F : Multiset ℕ} (a : Step D E) (b : Step D F) : E=F := by
  obtain ⟨d,K,T,_,hD,hT,hTd,hKT,rfl⟩ := a
  obtain ⟨e,U,W,_,hD',hW,hWe,hUW,rfl⟩ := b
  have max_d : ∀ x∈D,x≤d := by
    intro x h
    rw [hD,mem_add,mem_cons] at h
    rcases h with hk|rfl|ht
    · exact (hKT x hk).1
    · exact le_rfl
    · exact (hTd x ht).2
  have max_e : ∀ x∈D,x≤e := by
    intro x h
    rw [hD',mem_add,mem_cons] at h
    rcases h with hk|rfl|ht
    · exact (hUW x hk).1
    · exact le_rfl
    · exact (hWe x ht).2
  have de : d=e := le_antisymm (max_e d (by simp [hD])) (max_d e (by simp [hD']))
  rw [← de] at hD' hW hWe hUW
  have h : K+T=U+W := by
    have H := hD.symm.trans hD'
    simpa only [add_cons,cons_inj_right] using H
  have TE : T=W := same_selected h (hT.trans hW.symm)
    (fun a ha => (hKT a ha).2) (fun a ha => (hUW a ha).2)
  subst W
  rw [add_right_cancel h]

private theorem no_step_when_zero {D E : Multiset ℕ} (h : ∀ x∈D,x=0) :
    ¬Step D E := by
  rintro ⟨d,K,T,hd,rfl,_,_,_,_⟩
  have z := h d (by simp)
  omega

theorem replay_unique {D : Multiset ℕ} {a b : ℕ} (h : Replay D a) (k : Replay D b) : a=b := by
  induction h generalizing b with
  | done D h =>
    cases k with
    | done => rfl
    | step hs _ => exact (no_step_when_zero h hs).elim
  | @step D E r hs rest ih =>
    cases k with
    | done D0 h0 => exact (no_step_when_zero h0 hs).elim
    | @step _ F _ ht tail =>
      have e := step_unique hs ht
      exact ih (e.symm ▸ tail)

theorem exact_cubic (k r : ℕ) (h : Replay (replicate (4*k) 3) r) : r=k :=
  replay_unique h (cubic_replay k)

#print axioms exact_cubic
#print axioms cubic_replay
#print axioms degrees_of_cubic
end CubicResidue
