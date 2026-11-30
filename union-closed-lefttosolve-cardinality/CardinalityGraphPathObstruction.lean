import CardinalityGraphEdgeAugmentation

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq W]

/-- On four distinct vertices inducing a path, four valid source sets
contain the middle edge, but only three possible smaller valid sets
avoid it. Thus no monotone injection can use that fixed edge. This is
an obstruction to the injection method, not to the weighted inequality. -/
theorem graph_induced_path_obstructs_monotone_injection
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (a u v b : W) (aT : a∈T) (uT : u∈T) (vT : v∈T) (bT : b∈T)
    (av : a≠v) (bu : b≠u)
    (au : graphAdjacent E ends a u) (uv : graphAdjacent E ends u v)
    (vb : graphAdjacent E ends v b) (noab : ¬graphAdjacent E ends a b)
    (noav : ¬graphAdjacent E ends a v) (noub : ¬graphAdjacent E ends u b)
    (g : Finset W→Finset W)
    (maps : ∀ S⊆T,graphNoIsolates E ends S→u∈S→v∈S→
      g S⊆S ∧ graphNoIsolates E ends (g S) ∧ ¬({u,v}:Finset W)⊆g S)
    (inj : Set.InjOn g {S | S⊆T ∧ graphNoIsolates E ends S ∧ u∈S ∧ v∈S}) :
    False := by
  classical
  let P : Finset W := {a,b}
  let M : Finset W := {u,v}
  let X := P.powerset
  let C : Finset (Finset W) := {∅,{a,u},{v,b}}
  have sy {x y : W} := @graphAdjacent_symm V W _ E ends x y
  have ab : a≠b := fun r => noub (r ▸ sy au)
  have pd : Disjoint P M := by
    apply disjoint_left.mpr
    intro x p m
    simp only [P,mem_insert,mem_singleton] at p
    simp only [M,mem_insert,mem_singleton] at m
    rcases p with rfl|rfl
    · exact m.elim au.1 av
    · exact m.elim bu vb.1.symm
  have allSrc (A : Finset W) (h : A∈X) :
      (A∪M)⊆T ∧ graphNoIsolates E ends (A∪M) ∧ u∈A∪M ∧ v∈A∪M := by
    have mU : u∈A∪M := mem_union_right _ (mem_insert_self _ _)
    have mV : v∈A∪M := mem_union_right _ (mem_insert_of_mem (mem_singleton_self v))
    have pr := mem_powerset.mp h
    refine ⟨union_subset (pr.trans (insert_subset aT (singleton_subset_iff.mpr bT)))
      (insert_subset uT (singleton_subset_iff.mpr vT)),?_,mU,mV⟩
    intro x xs
    rcases mem_union.mp xs with ax|mx
    · have w := pr ax
      simp only [P,mem_insert,mem_singleton] at w
      rcases w with rfl|rfl
      · exact ⟨u,mU,au⟩
      · exact ⟨v,mV,sy vb⟩
    · simp only [M,mem_insert,mem_singleton] at mx
      rcases mx with rfl|rfl
      · exact ⟨v,mV,uv⟩
      · exact ⟨u,mU,sy uv⟩
  have restrict_target (R : Finset W) (sub : R⊆P∪M)
      (good : graphNoIsolates E ends R) (both : ¬M⊆R) : R∈C := by
    have shape (x : W) (r : x∈R) : x=a ∨ x=b ∨ x=u ∨ x=v := by
      have w := sub r
      simp only [P,M,mem_union,mem_insert,mem_singleton] at w
      tauto
    have onlyA (r : a∈R) : u∈R := by
      obtain ⟨x,xR,e⟩ := good a r
      rcases shape x xR with rfl|rfl|rfl|rfl
      · exact False.elim (e.1 rfl)
      · exact False.elim (noab e)
      · exact xR
      · exact False.elim (noav e)
    have onlyB (r : b∈R) : v∈R := by
      obtain ⟨x,xR,e⟩ := good b r
      rcases shape x xR with rfl|rfl|rfl|rfl
      · exact False.elim (noab (sy e))
      · exact False.elim (e.1 rfl)
      · exact False.elim (noub (sy e))
      · exact xR
    have target (x : W) (r : x∈R) : x∈({a,u}:Finset W) ∨ x∈({v,b}:Finset W) := by
      rcases shape x r with rfl|rfl|rfl|rfl <;> simp
    by_cases ur : u∈R
    · have vr : v∉R := fun w => both (insert_subset ur (singleton_subset_iff.mpr w))
      obtain ⟨x,xR,edge⟩ := good u ur
      have ar : a∈R := by
        rcases shape x xR with rfl|rfl|rfl|rfl
        · exact xR
        · exact False.elim (noub edge)
        · exact False.elim (edge.1 rfl)
        · exact False.elim (vr xR)
      have br : b∉R := fun w => vr (onlyB w)
      have eq : R=({a,u}:Finset W) := by
        apply Subset.antisymm _ (insert_subset ar (singleton_subset_iff.mpr ur))
        intro x xr
        rcases shape x xr with rfl|rfl|rfl|rfl
        · exact mem_insert_self _ _
        · exact False.elim (br xr)
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact False.elim (vr xr)
      simp [C,eq]
    · by_cases vr : v∈R
      · obtain ⟨x,xR,edge⟩ := good v vr
        have br : b∈R := by
          rcases shape x xR with rfl|rfl|rfl|rfl
          · exact False.elim (noav (sy edge))
          · exact xR
          · exact False.elim (ur xR)
          · exact False.elim (edge.1 rfl)
        have ar : a∉R := fun w => ur (onlyA w)
        have eq : R=({v,b}:Finset W) := by
          apply Subset.antisymm _ (insert_subset vr (singleton_subset_iff.mpr br))
          intro x xr
          rcases shape x xr with rfl|rfl|rfl|rfl
          · exact False.elim (ar xr)
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact False.elim (ur xr)
          · exact mem_insert_self _ _
        simp [C,eq]
      · have eq : R=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x xr
          rcases shape x xr with rfl|rfl|rfl|rfl
          · exact ur (onlyA xr)
          · exact vr (onlyB xr)
          · exact ur xr
          · exact vr xr
        simp [C,eq]
  have into (A : Finset W) (h : A∈X) : g (A∪M)∈C := by
    obtain ⟨t,live,hu,hv⟩ := allSrc A h
    obtain ⟨m,ok,no⟩ := maps (A∪M) t live hu hv
    exact restrict_target _ (m.trans (union_subset_union (mem_powerset.mp h) Subset.rfl)) ok no
  have injective : Set.InjOn (fun A : Finset W => g (A∪M)) (↑X : Set (Finset W)) := by
    intro A x B y e
    have eq := inj (allSrc A x) (allSrc B y) e
    have da := pd.mono_left (mem_powerset.mp x)
    have db := pd.mono_left (mem_powerset.mp y)
    have z := congrArg (fun S : Finset W => S\M) eq
    rwa [union_sdiff_cancel_right da,union_sdiff_cancel_right db] at z
  have covers := card_le_card_of_injOn _ into injective
  have four : X.card=4 := by simp [X,P,ab]
  have three : C.card≤3 := by
    unfold C
    calc
      #({∅,{a,u},{v,b}} : Finset (Finset W)) ≤ #({{a,u},{v,b}} : Finset (Finset W))+1 :=
        card_insert_le _ _
      _ ≤ 3 := by
        have h := card_insert_le ({a,u}:Finset W) ({{v,b}}:Finset (Finset W))
        simp only [card_singleton] at h
        omega
  omega

#print axioms graph_induced_path_obstructs_monotone_injection
end UnionClosedBoundary
