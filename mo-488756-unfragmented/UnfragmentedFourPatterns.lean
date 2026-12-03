import UnfragmentedHereditary
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! Convenient four-vertex obstructions, expressed using strict edge comparisons. -/
namespace UnfragmentedSets
open Finset
set_option linter.unusedSectionVars false

variable {X W : Type*} [DecidableEq X] [LinearOrder W]
variable (w : X → X → W)

def SymmetricWeights : Prop := ∀ a b,w a b=w b a

/-- Distinct unordered pairs receive distinct weights. -/
def DistinctWeights : Prop :=
  ∀ a b c d,a≠b → c≠d → w a b=w c d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem too_heavy {s : Finset X} {x y a b : X}
    (hy : y∈s) (ha : a∈s) (hb : b∈s)
    (yx : y≠x) (ax : a≠x) (bx : b≠x) (ab : a≠b)
    (lt : w a b<w x y) : ¬Removable (·≤·) w s x :=
  fun h=>(not_le_of_gt lt) (h y hy yx a ha ax b hb bx ab)

def Four (u v a b : X) : Finset X := {u,v,a,b}

theorem four_card {u v a b : X} (uv : u≠v) (ua : u≠a) (ub : u≠b)
    (va : v≠a) (vb : v≠b) (ab : a≠b) :
    (Four u v a b).card=4 := by simp [Four,uv,ua,ub,va,vb,ab]

theorem four_subset {s : Finset X} {u v a b : X} (us : u∈s) (vs : v∈s)
    (as : a∈s) (bs : b∈s) : Four u v a b⊆s := by
  intro x hx
  simp only [Four,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

theorem two_disjoint_low {u v a b : X}
    (uv : u≠v) (ua : u≠a) (ub : u≠b) (va : v≠a) (vb : v≠b) (ab : a≠b)
    (hu : w a b<w u a) (hv : w a b<w v a)
    (ha : w u v<w a u) (hb : w u v<w b u) :
    ¬Fragmented (·≤·) w (Four u v a b) := by
  apply no_move_not_fragmented (⟨u,by simp [Four]⟩ : (Four u v a b).Nonempty)
  intro x hx
  simp only [Four,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ua.symm ua.symm ub.symm ab hu
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) va.symm va.symm vb.symm ab hv
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ua ua va uv ha
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ub ub vb uv hb

theorem both_early_endpoints {u x a b : X} (sym : SymmetricWeights w)
    (ux : u≠x) (ua : u≠a) (ub : u≠b) (xa : x≠a) (_xb : x≠b) (ab : a≠b)
    (aLow : w u a<w a b) (bLow : w u b<w a b) (late : w a b<w u x) :
    ¬Fragmented (·≤·) w (Four u x a b) := by
  apply no_move_not_fragmented (⟨u,by simp [Four]⟩ : (Four u x a b).Nonempty)
  intro t ht
  simp only [Four,mem_insert,mem_singleton] at ht
  rcases ht with h|h|h|h <;> subst t
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ux.symm ua.symm ub.symm ab late
  · have e : w u a<w x u := by rw [sym x u]; exact aLow.trans late
    exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ux ux xa.symm ua e
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ab.symm ua ab.symm ub bLow
  · have e : w u a<w b a := by rw [sym b a]; exact aLow
    exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ab ub ab ua e

theorem one_early_endpoint {u y a b : X} (sym : SymmetricWeights w)
    (uy : u≠y) (ua : u≠a) (ub : u≠b) (ya : y≠a) (yb : y≠b) (ab : a≠b)
    (yLow : w u y<w a b) (aLow : w u a<w a b) (late : w a b<w u b) (fMin : w a b≤w y a) :
    ¬Fragmented (·≤·) w (Four u y a b) := by
  apply no_move_not_fragmented (⟨u,by simp [Four]⟩ : (Four u y a b).Nonempty)
  intro t ht
  simp only [Four,mem_insert,mem_singleton] at ht
  rcases ht with h|h|h|h <;> subst t
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ub.symm ua.symm ub.symm ab late
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ya.symm uy ya.symm ua (aLow.trans_le fMin)
  · exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ab.symm ua ya uy yLow
  · have e : w u y<w b a := by rw [sym b a]; exact yLow
    exact too_heavy w (by simp [Four]) (by simp [Four]) (by simp [Four]) ab ub yb uy e

theorem edge_minimum {s : Finset X} (allowed : X→X→Prop)
    (has : ∃ a∈s,∃ b∈s,a≠b ∧ allowed a b) :
    ∃ a∈s,∃ b∈s,a≠b ∧ allowed a b ∧
      ∀ x∈s,∀ y∈s,x≠y→allowed x y→w a b≤w x y := by
  classical
  let E : Finset (X×X) := (s ×ˢ s).filter (fun p=>p.1≠p.2 ∧ allowed p.1 p.2)
  let values := E.image (fun p=>w p.1 p.2)
  have mem {x y} : (x,y)∈E ↔ x∈s ∧ y∈s ∧ x≠y ∧ allowed x y := by
    simp [E,and_assoc]
  have nE : E.Nonempty := by
    obtain ⟨a,ha,b,hb,ne,al⟩ := has
    exact ⟨(a,b),mem.mpr ⟨ha,hb,ne,al⟩⟩
  have h := Finset.min'_mem values (nE.image _)
  obtain ⟨⟨a,b⟩,eA,eq⟩ := mem_image.mp h
  obtain ⟨ha,hb,ab,al⟩ := mem.mp eA
  refine ⟨a,ha,b,hb,ab,al,?_⟩
  intro x hx y hy ne thenAllowed
  rw [eq]
  exact Finset.min'_le values _ (mem_image.mpr ⟨(x,y),mem.mpr ⟨hx,hy,ne,thenAllowed⟩,rfl⟩)

end UnfragmentedSets
