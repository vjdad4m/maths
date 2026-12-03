import UnfragmentedFourPatterns
import Mathlib.Tactic.Push

/-! With distinct pair weights, four elements always witness nonfragmentation. -/
namespace UnfragmentedSets
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

variable {X W : Type*} [DecidableEq X] [LinearOrder W]
variable (w : X → X → W)

def HasFourObstruction (s : Finset X) : Prop :=
  ∃ t⊆s,t.card=4 ∧ ¬ Fragmented (·≤·) w t

private theorem pack {s : Finset X} {u v a b : X}
    (us : u∈s) (vs : v∈s) (as : a∈s) (bs : b∈s)
    (uv : u≠v) (ua : u≠a) (ub : u≠b) (va : v≠a) (vb : v≠b) (ab : a≠b)
    (h : ¬ Fragmented (·≤·) w (Four u v a b)) : HasFourObstruction w s :=
  ⟨Four u v a b,four_subset us vs as bs,four_card uv ua ub va vb ab,h⟩

private theorem weight_ne (inj : DistinctWeights w) {a b c d : X}
    (ab : a≠b) (cd : c≠d) (h : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) : w a b≠w c d :=
  fun e=>h (inj a b c d ab cd e)

private theorem late_leaf_group {s : Finset X} {u y z a b : X} (sym : SymmetricWeights w)
    (inj : DistinctWeights w) (us : u∈s) (ys : y∈s) (zs : z∈s) (as : a∈s) (bs : b∈s)
    (uy : u≠y) (uz : u≠z) (yz : y≠z) (ua : u≠a) (ub : u≠b) (ab : a≠b)
    (hy : w u y<w a b) (hz : w u z<w a b)
    (fMin : ∀ i∈s,∀ j∈s,i≠j→i≠u∧j≠u→w a b≤w i j)
    (bLate : w a b<w u b) :
    HasFourObstruction w s := by
  have yb : y≠b := fun e=>(lt_asymm (e ▸ hy) bLate)
  have zb : z≠b := fun e=>(lt_asymm (e ▸ hz) bLate)
  by_cases aEarly : w u a<w a b
  · have choose : ∃ p∈s,u≠p ∧ p≠a ∧ p≠b ∧ w u p<w a b := by
      by_cases ya : y=a
      · exact ⟨z,zs,uz,fun h=>yz (ya.trans h.symm),zb,hz⟩
      · exact ⟨y,ys,uy,ya,yb,hy⟩
    obtain ⟨p,ps,up,pa,pb,pr⟩ := choose
    exact pack w us ps as bs up ua ub pa pb ab
      (one_early_endpoint w sym up ua ub pa pb ab pr aEarly bLate (fMin p ps a as pa ⟨up.symm,ua.symm⟩))
  · have aLate : w a b<w u a := lt_of_le_of_ne (le_of_not_gt aEarly)
      (weight_ne w inj ab ua (by grind))
    have ya : y≠a := fun e=>lt_asymm (e ▸ hy) aLate
    have fy : w a b<w y a := lt_of_le_of_ne (fMin y ys a as ya ⟨uy.symm,ua.symm⟩)
      (weight_ne w inj ab ya (by grind))
    have yau : w u y<w a u := by rw [sym a u]; exact hy.trans aLate
    have ybu : w u y<w b u := by rw [sym b u]; exact hy.trans bLate
    exact pack w us ys as bs uy ua ub ya yb ab
      (two_disjoint_low w uy ua ub ya yb ab aLate fy yau ybu)

private theorem common_early_center {s : Finset X} {u v z : X}
    (sym : SymmetricWeights w) (inj : DistinctWeights w)
    (us : u∈s) (vs : v∈s) (zs : z∈s) (uv : u≠v) (uz : u≠z) (vz : v≠z)
    (early : ∀ a∈s,∀ b∈s,a≠b→a≠u→b≠u→w u v<w a b ∧ w u z<w a b)
    (irreducible : ∀ x∈s,¬ Removable (·≤·) w s x) :
    HasFourObstruction w s := by
  have fail := irreducible u us
  unfold Removable at fail
  push Not at fail
  obtain ⟨x,xs,xu,c,cs,cu,d,ds,du,cd,h⟩ := fail
  have existsEdge : ∃ i∈s,∃ j∈s,i≠j ∧ (i≠u ∧ j≠u) := ⟨c,cs,d,ds,cd,cu,du⟩
  obtain ⟨a,as,b,bs,ab,⟨au,bu⟩,fMin⟩ :=
    edge_minimum w (fun a b=>a≠u ∧ b≠u) existsEdge
  obtain ⟨av,bz⟩ := early a as b bs ab au bu
  have late : w a b<w u x := (fMin c cs d ds cd ⟨cu,du⟩).trans_lt h
  by_cases aEarly : w u a<w a b
  · by_cases bEarly : w u b<w a b
    · have xa : x≠a := fun e=>lt_asymm (e ▸ late) aEarly
      have xb : x≠b := fun e=>lt_asymm (e ▸ late) bEarly
      exact pack w us xs as bs xu.symm au.symm bu.symm xa xb ab
        (both_early_endpoints w sym xu.symm au.symm bu.symm xa xb ab aEarly bEarly late)
    · have bLate : w a b<w u b := lt_of_le_of_ne (le_of_not_gt bEarly)
        (weight_ne w inj ab bu.symm (by grind))
      exact late_leaf_group w sym inj us vs zs as bs uv uz vz au.symm bu.symm ab av bz fMin bLate
  · have aLate : w a b<w u a := lt_of_le_of_ne (le_of_not_gt aEarly)
      (weight_ne w inj ab au.symm (by grind))
    have H := late_leaf_group w sym inj us vs zs bs as uv uz vz bu.symm au.symm ab.symm
    rw [sym b a] at H
    exact H av bz fMin aLate

/-- The first two pairs either already witness failure or share a candidate center. -/
theorem four_of_irreducible {s : Finset X} (sym : SymmetricWeights w) (inj : DistinctWeights w)
    (sn : s.Nonempty) (irreducible : ∀ x∈s,¬Removable (·≤·) w s x) :
    HasFourObstruction w s := by
  obtain ⟨r,rs⟩ := sn
  have fail := irreducible r rs
  unfold Removable at fail
  push Not at fail
  obtain ⟨t,ts,tr,_,_,_,_,_,_,_,_⟩ := fail
  have someEdge : ∃ a∈s,∃ b∈s,a≠b ∧ True := ⟨r,rs,t,ts,tr.symm,trivial⟩
  obtain ⟨u,us,v,vs,uv,_,mn⟩ := edge_minimum w (fun _ _=>True) someEdge
  have failU := irreducible u us
  unfold Removable at failU
  push Not at failU
  obtain ⟨_,_,_,c,cs,cu,d,ds,du,cd,_⟩ := failU
  have cWeight : w c d≠w u v := weight_ne w inj cd uv (by grind)
  have more : ∃ a∈s,∃ b∈s,a≠b ∧ w a b≠w u v := ⟨c,cs,d,ds,cd,cWeight⟩
  obtain ⟨a,as,b,bs,ab,ne₁,mn2⟩ := edge_minimum w (fun a b=>w a b≠w u v) more
  have earliest {x y : X} (xs : x∈s) (ys : y∈s) (xy : x≠y)
      (ne : ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u))) : w u v<w x y := by
    exact lt_of_le_of_ne (mn x xs y ys xy trivial) (weight_ne w inj xy uv ne).symm
  have second_lt {x y : X} (xs : x∈s) (ys : y∈s) (xy : x≠y)
      (n1 : ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u)))
      (n2 : ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a))) : w a b<w x y := by
    exact lt_of_le_of_ne (mn2 x xs y ys xy (weight_ne w inj xy uv n1))
      (weight_ne w inj xy ab n2).symm
  have centered {x y z : X} (xs : x∈s) (ys : y∈s) (zs : z∈s)
      (xy : x≠y) (xz : x≠z)
      (one : w x y=w u v) (two : w x z=w a b) : HasFourObstruction w s := by
    have yz : y≠z := fun eq=>ne₁ (two.symm.trans ((congrArg (w x) eq).symm.trans one))
    apply common_early_center w sym inj xs ys zs xy xz yz _ irreducible
    intro p ps q qs pq px qx
    have nf : w p q≠w u v := by
      rw [←one]
      exact weight_ne w inj pq xy (by grind)
    have ns : w p q≠w a b := by
      rw [←two]
      exact weight_ne w inj pq xz (by grind)
    rw [one,two]
    refine ⟨lt_of_le_of_ne (mn p ps q qs pq trivial) nf.symm,
      lt_of_le_of_ne (mn2 p ps q qs pq nf) ns.symm⟩
  by_cases ua : u=a
  · subst a
    exact centered us vs bs uv ab rfl rfl
  · by_cases ub : u=b
    · subst b
      exact centered us vs as uv ab.symm rfl (sym u a)
    · by_cases va : v=a
      · subst a
        exact centered vs us bs uv.symm ab (sym v u) rfl
      · by_cases vb : v=b
        · subst b
          exact centered vs us as uv.symm ab.symm (sym v u) (sym v a)
        · have h1 := second_lt us as ua (by grind) (by grind)
          have h2 := second_lt vs as va (by grind) (by grind)
          have h3 := earliest as us (fun q=>ua q.symm) (by grind)
          have h4 := earliest bs us (fun q=>ub q.symm) (by grind)
          exact pack w us vs as bs uv ua ub va vb ab
            (two_disjoint_low w uv ua ub va vb ab h1 h2 h3 h4)

theorem unfragmented_iff_four {s : Finset X} (sym : SymmetricWeights w) (inj : DistinctWeights w) :
    ¬Fragmented (·≤·) w s ↔ HasFourObstruction w s := by
  constructor
  · intro h
    obtain ⟨t,ts,nt,irreducible⟩ := irreducible_core h
    obtain ⟨q,qt,n,bad⟩ := four_of_irreducible w sym inj nt irreducible
    exact ⟨q,qt.trans ts,n,bad⟩
  · rintro ⟨q,qs,_,bad⟩ h
    exact bad (h.subset qs)

#print axioms unfragmented_iff_four
end UnfragmentedSets
