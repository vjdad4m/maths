import Split

/-!
# Capacity checks for mutually incompatible open vertices

An explicitly proposed subset of the frontier must be pairwise
incompatible. Every omitted pair needs a verified two- or six-edge
witness, just as at a normal split.
-/

namespace Erdos64.Prefix.Split.State
open Finset Replay
variable {n : ℕ} (a : State n)

def clash (hints : List (Path n)) (x z : Fin n) : Bool :=
  x == z || common a.s a.M {x,z} || hints.any (onPath a.s a.M {x,z})

def conflict (C : Finset (Fin n)) (hints : List (Path n)) : Bool :=
  decide (∀ x ∈ C, x ∈ a.s ∧ deg a.s a.M x < slots a.r a.b x) &&
  decide (n - #a.s + (if a.b = none then 1 else 0) <
      #C + #(C.filter fun x => deg a.s a.M x + 2 ≤ slots a.r a.b x)) &&
  decide (∀ x ∈ C, ∀ z ∈ C, a.clash hints x z = true)

theorem clique (C : Finset (Fin n)) (hints : List (Path n))
    (h : a.conflict C hints = true) : a.closed := by
  simp only [conflict,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hn⟩,hp⟩ := h
  have hc' : C ⊆ front a.r a.s (matrixEdge a.M) a.b := by
    rw [← active_eq]
    exact fun x hx => mem_filter.mpr (hc x hx)
  apply Refuted.incompatible C hc'
  · intro x hx z hz hne
    have hs : ({x,z} : Finset (Fin n)) ⊆ a.s := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact (hc _ hx).1
      · exact (hc _ hz).1
    have hcl := hp x hx z hz
    simp only [clash,Bool.or_eq_true,beq_iff_eq,hne,false_or] at hcl
    rcases hcl with h4 | h8
    · convert common_blocked a.s a.M _ hs h4 using 1
      ext i
      simp
    · obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h8
      convert six_blocked a.s a.M _ hs (onPath_sound w hw) using 1
      ext i
      simp
  · have eq (x : Fin n) : slots a.r a.b x = quota a.r a.b x := by
      unfold slots quota
      split <;> rfl
    simp only [deg_eq,eq] at hn
    by_cases hb : a.b = none <;>
      simpa only [Fintype.card_fin,hb,if_true,if_false] using hn

#print axioms clique
end Erdos64.Prefix.Split.State
