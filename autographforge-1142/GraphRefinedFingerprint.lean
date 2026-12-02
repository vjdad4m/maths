import CommonNeighborFingerprint

/-! Relabeling-invariant finite fingerprints from common-neighbor counts. -/
namespace CubicAttachment.CommonNeighbor
open Finset SimpleGraph

variable {V : Type*} [Fintype V]

def sumAround (G : SimpleGraph V) [DecidableRel G.Adj] (weight : V→ℕ) (a : V) : ℕ :=
  ∑ b, if G.Adj a b then weight b else 0

def score5 (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ :=
  ∑ b, count G a b * sumAround G (count G a) b

def moment (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ a, (sumAround G (localScore G) a)^2

def rootedSignature (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ×ℕ×ℕ×ℕ×ℕ×ℕ :=
  let s := signature G
  (s.1,s.2,localScore G a,∑ x,score5 G x,score5 G a,moment G)

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem sumAround_iso (f : G ≃g H) (g h : V→ℕ) (e : ∀ x,h (f x)=g x) (a : V) :
    sumAround H h (f a)=sumAround G g a := by
  unfold sumAround
  calc
    _ = ∑ x, if H.Adj (f a) (f x) then h (f x) else 0 := (f.toEquiv.sum_comp _).symm
    _ = _ := sum_congr rfl fun x _=>by simp only [f.map_rel_iff,e x]

theorem score5_iso (f : G ≃g H) (a : V) : score5 H (f a)=score5 G a := by
  unfold score5
  calc
    _ = ∑ x, count H (f a) (f x)*sumAround H (count H (f a)) (f x) :=
      (f.toEquiv.sum_comp _).symm
    _ = _ := sum_congr rfl fun x _=>by rw [count_iso f a x,sumAround_iso f _ _ (count_iso f a) x]

theorem moment_iso (f : G ≃g H) : moment G=moment H := by
  symm
  unfold moment
  calc
    _ = ∑ x, (sumAround H (localScore H) (f x))^2 := (f.toEquiv.sum_comp _).symm
    _ = _ := sum_congr rfl fun x _=>by rw [sumAround_iso f _ _ (localScore_iso f) x]

theorem rootedSignature_iso (f : G ≃g H) (a : V) :
    rootedSignature G a=rootedSignature H (f a) := by
  have e : (∑ x,score5 H x)=(∑ x,score5 G x) := by
    calc
      _ = ∑ x,score5 H (f x) := (f.toEquiv.sum_comp _).symm
      _ = _ := sum_congr rfl fun x _=>score5_iso f x
  simp only [rootedSignature,signature_iso f,localScore_iso f a,score5_iso f a,moment_iso f,e]

#print axioms rootedSignature_iso
end CubicAttachment.CommonNeighbor
