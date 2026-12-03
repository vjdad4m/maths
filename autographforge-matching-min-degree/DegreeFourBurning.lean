import PathBurningExact
import Mathlib.Tactic.FinCases

namespace MaximumMatchingAugment.DegreeFourBurning
open SimpleGraph PathBurningExact
abbrev V := Fin 40
abbrev W := Fin 37

def E (a b : V) : Prop :=
  (a.val<37 ∧ b.val<37 ∧ (a.val+1=b.val ∨ b.val+1=a.val)) ∨
  (a.val=0 ∧ 37≤b.val) ∨ (b.val=0 ∧ 37≤a.val)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>by
    rcases h with ⟨a,b,c⟩|h|h
    · exact Or.inl ⟨b,a,c.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h=>by
    rcases h with ⟨_,_,a|a⟩|⟨a,b⟩|⟨a,b⟩ <;> omega⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

def proj (a : V) : W := ⟨if a.val<37 then a.val else 0,by split <;> omega⟩
def lift (a : W) : V := ⟨a.val,by have := a.isLt; omega⟩
private theorem lproj (a : W) : proj (lift a)=a := by
  apply Fin.ext
  change (if a.val<37 then a.val else 0)=a.val
  rw [if_pos a.isLt]

private theorem proj_edge {a b : V} (e : graph.Adj a b) :
    proj a=proj b ∨ (pathGraph 37).Adj (proj a) (proj b) := by
  change E a b at e
  rcases e with ⟨ha,hb,h⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · right
    apply pathGraph_adj.mpr
    simpa [proj,ha,hb] using h
  · left
    apply Fin.ext
    have sa : a.val<37 := by omega
    dsimp [proj]
    rw [if_pos sa,if_neg (by omega : ¬b.val<37),ha]
  · left
    apply Fin.ext
    have sb : b.val<37 := by omega
    dsimp [proj]
    rw [if_pos sb,if_neg (by omega : ¬a.val<37),ha]

private theorem cast_start_length {a b c : W} (e : a=b) (p : (pathGraph 37).Walk b c) :
    (e.symm ▸ p : (pathGraph 37).Walk a c).length=p.length := by
  subst b
  rfl

private theorem cast_end_length {a b c : W} (e : b=c) (p : (pathGraph 37).Walk a b) :
    (e ▸ p : (pathGraph 37).Walk a c).length=p.length := by
  subst c
  rfl

private theorem walks_project {a b : V} (p : graph.Walk a b) :
    ∃ q : (pathGraph 37).Walk (proj a) (proj b),q.length≤p.length := by
  induction p with
  | nil => exact ⟨.nil,by simp⟩
  | cons e p IH =>
    obtain ⟨q,hq⟩ := IH
    rcases proj_edge e with same|edge
    · exact ⟨same.symm ▸ q,by rw [cast_start_length same q]; simp only [Walk.length_cons]; omega⟩
    · exact ⟨.cons edge q,by simp only [Walk.length_cons]; omega⟩

theorem burn_projection {k : ℕ} (h : Burns graph k) : Burns (pathGraph 37) k := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun i=>proj (s i),?_⟩
  intro a
  obtain ⟨i,p,hp⟩ := hs (lift a)
  obtain ⟨q,hq⟩ := walks_project p
  refine ⟨i,?_,?_⟩
  · exact lproj a ▸ q
  · have hh : (lproj a ▸ q).length=q.length := cast_end_length (lproj a) q
    exact hh.le.trans (hq.trans hp)

theorem lower : 7≤burning graph := by
  have trivialBurn : Burns graph 40 :=
    ⟨id,fun a=>⟨a,.nil,Nat.zero_le _⟩⟩
  have active : Burns graph (burning graph) := Nat.sInf_mem (s:={n | Burns graph n}) ⟨40,trivialBurn⟩
  have size := (burns_iff_square (G:=pathGraph 37) (by decide : 0<37)
    (pathGraph_connected 36) (SimpleGraph.Iso.refl)).mp (burn_projection active)
  by_contra! h
  have b := Nat.mul_le_mul (show burning graph≤6 by omega) (show burning graph≤6 by omega)
  rw [pow_two] at size
  omega

theorem max_degree : graph.maxDegree=4 := by decide

theorem row5158_counterexample : 5*graph.maxDegree≤3*burning graph ∧ ¬∀ a,graph.degree a≤3 := by
  rw [max_degree]
  refine ⟨by have h := lower; omega,?_⟩
  intro d
  have h := graph.maxDegree_le_of_forall_degree_le 3 d
  rw [max_degree] at h
  omega

#print axioms burn_projection
#print axioms row5158_counterexample
end MaximumMatchingAugment.DegreeFourBurning
