import ThirteenModels

/-! Rooted walk counts and a short trace distinguish the eleven examples. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def walkCount {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : ℕ→W→W→ℕ
  | 0,a,b => if a=b then 1 else 0
  | k+1,a,b => ∑ x, if H.Adj a x then walkCount H k x b else 0

theorem walkCount_iso {W : Type*} [Fintype W] [DecidableEq W] {H J : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel J.Adj] (f : H ≃g J) (k : ℕ) (a b : W) :
    walkCount J k (f a) (f b)=walkCount H k a b := by
  induction k generalizing a b with
  | zero => simp [walkCount]
  | succ k ih =>
    simp only [walkCount]
    calc
      (∑ x,if J.Adj (f a) x then walkCount J k x (f b) else 0) =
          ∑ x,if J.Adj (f a) (f x) then walkCount J k (f x) (f b) else 0 :=
        (f.toEquiv.sum_comp _).symm
      _ = ∑ x,if H.Adj a x then walkCount H k x b else 0 := by
        exact sum_congr rfl fun x _=>by simp only [f.map_rel_iff,ih]

def signature (m : Model) : ℕ×ℕ×ℕ×ℕ :=
  (walkCount (model m) 4 12 12,walkCount (model m) 5 12 12,walkCount (model m) 6 12 12,
    ∑ a,walkCount (model m) 4 a a)

theorem signature_iso {i j : Model} (f : model i≃g model j) : signature i=signature j := by
  have P : f (12:V)=12 := by
    have H := f.degree_eq (12:V)
    rw [model_degree,model_degree] at H
    simpa using H
  have trace : (∑ a,walkCount (model j) 4 a a)=(∑ a,walkCount (model i) 4 a a) := by
    calc
      (∑ a,walkCount (model j) 4 a a)=(∑ a,walkCount (model j) 4 (f a) (f a)) :=
        (f.toEquiv.sum_comp _).symm
      _ = _ := sum_congr rfl (fun a _=>walkCount_iso f 4 a a)
  have w (k : ℕ) : walkCount (model j) k 12 12=walkCount (model i) k 12 12 := by
    have e := walkCount_iso f k (12:V) (12:V)
    rwa [P] at e
  unfold signature
  rw [trace,w,w,w]

theorem signature_values : ∀ i : Model,signature i =
    (![ (8,2,42,210),(8,2,44,210),(8,4,40,218),(8,4,40,202),(8,2,44,226),
        (8,0,48,218),(10,0,62,226),(10,2,58,218),(10,0,60,218),(10,0,58,218),
        (12,0,80,242)] : Model→ℕ×ℕ×ℕ×ℕ) i := by
  intro i
  fin_cases i <;> decide

theorem different_models {i j : Model} (different : i≠j) : IsEmpty (model i≃g model j) := by
  constructor
  intro f
  apply different
  have E := signature_iso f
  rw [signature_values,signature_values] at E
  have inj : Function.Injective
      (![ (8,2,42,210),(8,2,44,210),(8,4,40,218),(8,4,40,202),(8,2,44,226),
        (8,0,48,218),(10,0,62,226),(10,2,58,218),(10,0,60,218),(10,0,58,218),
        (12,0,80,242)] : Model→ℕ×ℕ×ℕ×ℕ) := by decide
  exact inj E

#print axioms different_models
end CubicAttachment.ThirteenPort
