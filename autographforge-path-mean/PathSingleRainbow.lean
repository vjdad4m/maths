import ExactPathMean

namespace PathSingleRainbow
open Finset SimpleGraph ExactPathMean CompleteCycle ClawFreeTree
open private neighbors_cap from ExactPathTotal
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

def Feasible {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (c : V→Option (Fin k)) : Prop :=
  ∀ v,c v=none → ∀ i : Fin k,∃ u,G.Adj v u ∧ c u=some i

def ColorWeight {V : Type*} [Fintype V] {k : ℕ} (c : V→Option (Fin k)) : ℕ :=
  (univ.filter (fun v=>c v≠none)).card

noncomputable def singleRainbowNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w|∃ c : V→Option (Fin k),Feasible G c ∧ ColorWeight c=w}

/-- GraphCalc's convention allows at most one color on each vertex. -/
theorem below_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (kp : 0<k) (cap : ∀ v,G.degree v<k) : singleRainbowNumber G k=Fintype.card V := by
  classical
  have full (c : V→Option (Fin k)) (ok : Feasible G c) :
      ColorWeight c=Fintype.card V := by
    have non (v : V) : c v≠none := by
      intro no
      choose s e col using ok v no
      let f (i : Fin k) : G.neighborFinset v := ⟨s i,(G.mem_neighborFinset _ _).mpr (e i)⟩
      have inj : Function.Injective f := by
        intro i j eq
        have same : s i=s j := congrArg Subtype.val eq
        have z := congrArg c same
        rw [col,col] at z
        exact Option.some.inj z
      have l := Fintype.card_le_of_injective f inj
      rw [Fintype.card_fin,Fintype.card_coe,card_neighborFinset_eq_degree] at l
      exact (Nat.not_le_of_lt (cap v)) l
    simp [ColorWeight,non]
  let S : Set ℕ := {w|∃ c : V→Option (Fin k),Feasible G c ∧ ColorWeight c=w}
  let c : V→Option (Fin k) := fun _=>some ⟨0,kp⟩
  have f : Feasible G c := by intro v no; simp [c] at no
  have e : Fintype.card V∈S := ⟨c,f,full c f⟩
  refine le_antisymm (Nat.sInf_le e) ?_
  obtain ⟨d,g,h⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,e⟩)
  change ColorWeight d=singleRainbowNumber G k at h
  exact (full d g).symm.le.trans_eq h

theorem exact_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    singleRainbowNumber G 3=Fintype.card V := by
  obtain ⟨n,_,⟨F⟩⟩ := claw_free_tree_path G tree claw
  apply below_degree (k:=3) G (by decide)
  intro v
  obtain ⟨i,rfl⟩ := F.surjective v
  rw [F.degree_eq]
  exact (neighbors_cap i).trans_lt (by decide)

theorem row1614 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    meanDistance G=((singleRainbowNumber G 3:ℚ)+1)/3 := by
  rw [exact_three G tree claw]
  exact row1615 G hn tree claw

#print axioms row1614
end PathSingleRainbow
