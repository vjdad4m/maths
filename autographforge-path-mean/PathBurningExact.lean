import ExactPathDiameterOuter
import TraceableBurn

open SimpleGraph Finset TraceableBurn
open private distance_exact D from ExactPathMean
open scoped BigOperators

namespace PathBurningExact
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Burns {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ source : Fin k → V,∀ v,∃ t : Fin k,∃ p : G.Walk (source t) v,
    p.length≤k-1-t.val

noncomputable def burning {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Burns G k}

theorem burns_of_cover {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    {k : ℕ} (h : Cover G k) : Burns G k := by
  obtain ⟨c,cover⟩ := h
  let flip : Fin k → Fin k := fun r => ⟨k-1-r.val,by have h := r.isLt; omega⟩
  refine ⟨fun t => c (flip t),?_⟩
  intro x
  obtain ⟨r,hr⟩ := cover x
  have inv : flip (flip r)=r := Fin.ext (by
    have h := r.isLt
    change k-1-(k-1-r.val)=r.val
    omega)
  refine ⟨flip r,?_⟩
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist (c (flip (flip r))) x
  refine ⟨p,?_⟩
  have hp' := hp.trans (congrArg (fun z : Fin k => G.dist (c z) x) inv)
  change p.length≤k-1-(k-1-r.val)
  have h := r.isLt
  calc
    p.length = G.dist (c r) x := hp'
    _ ≤ r.val := hr
    _ = k-1-(k-1-r.val) := by omega

private theorem dist_path {n : ℕ} (a b : Fin n) :
    (pathGraph n).dist a b=(a.val-b.val)+(b.val-a.val) := by
  have eq := distance_exact a b
  unfold D at eq
  exact_mod_cast eq

private theorem card_ball {n : ℕ} (a : Fin n) (r : ℕ) :
    ((univ : Finset (Fin n)).filter (fun b=>(pathGraph n).dist a b≤r)).card≤2*r+1 := by
  let S := (univ : Finset (Fin n)).filter (fun b=>(pathGraph n).dist a b≤r)
  have close (b : S) : a.val≤b.val.val+r ∧ b.val.val≤a.val+r := by
    have dd := (mem_filter.mp b.prop).2
    rw [dist_path] at dd
    omega
  let f (b : S) : Fin (2*r+1) :=
    ⟨b.val.val+r-a.val,by have u := close b; omega⟩
  have inj : Function.Injective f := by
    intro b c e
    have v := congrArg Fin.val e
    change b.val.val+r-a.val=c.val.val+r-a.val at v
    have u := close b
    have w := close c
    exact Subtype.ext (Fin.ext (by omega))
  have le := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_fin] at le

private theorem sum_odd (k : ℕ) : (∑ i : Fin k,(2*i.val+1))=k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring

private theorem cover_size {n k : ℕ} (h : Cover (pathGraph n) k) : n≤k^2 := by
  obtain ⟨c,hc⟩ := h
  let B (r : Fin k) := univ.filter (fun b=>(pathGraph n).dist (c r) b≤r.val)
  have ss : (univ : Finset (Fin n))⊆(univ : Finset (Fin k)).biUnion B := by
    intro v _
    obtain ⟨r,hr⟩ := hc v
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  have a := card_le_card ss
  rw [card_univ,Fintype.card_fin] at a
  have b := card_biUnion_le (s:=(univ : Finset (Fin k))) (t:=B)
  have d : (∑ r : Fin k,(B r).card)≤∑ r : Fin k,(2*r.val+1) :=
    sum_le_sum fun r _=>card_ball (c r) r.val
  rw [sum_odd] at d
  exact a.trans (b.trans d)

private theorem cover_of_burns {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : Burns G k) :
    Cover G k := by
  obtain ⟨c,hc⟩ := h
  let flip : Fin k→Fin k := fun i=>⟨k-1-i.val,by have z := i.isLt; omega⟩
  have invol (i : Fin k) : flip (flip i)=i := Fin.ext (by
    have z := i.isLt
    change k-1-(k-1-i.val)=i.val
    omega)
  refine ⟨fun r=>c (flip r),fun x=>?_⟩
  obtain ⟨t,p,l⟩ := hc x
  refine ⟨flip t,?_⟩
  change G.dist (c (flip (flip t))) x≤k-1-t.val
  rw [invol]
  exact (G.dist_le p).trans l

private theorem cover_pull {V : Type*} {G : SimpleGraph V} {n k : ℕ}
    (F : pathGraph n ≃g G) (h : Cover G k) : Cover (pathGraph n) k := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun r=>F.symm (c r),fun x=>?_⟩
  obtain ⟨r,hr⟩ := hc (F x)
  refine ⟨r,?_⟩
  rw [←CompleteCycle.iso_dist F (F.symm (c r)) x]
  have eq : F (F.symm (c r))=c r := F.toEquiv.apply_symm_apply _
  rwa [eq]

theorem burns_iff_square {V : Type*} {G : SimpleGraph V} {n k : ℕ}
    (hn : 0<n) (conn : G.Connected) (F : pathGraph n ≃g G) :
    Burns G k ↔ n≤k^2 := by
  constructor
  · exact fun h=>cover_size (cover_pull F (cover_of_burns h))
  · intro h
    apply burns_of_cover conn
    exact cover_of_enumeration conn hn h F.toEquiv
      (fun i j e=>F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl e)))

theorem burning_exact {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 0<n) (conn : G.Connected) (F : pathGraph n ≃g G) :
    burning G=(n-1).sqrt+1 := by
  let k := (n-1).sqrt+1
  have up : n≤k^2 := by
    have e := Nat.lt_succ_sqrt' (n-1)
    change n-1<k^2 at e
    omega
  have ex : Burns G k := (burns_iff_square hn conn F).mpr up
  apply le_antisymm (Nat.sInf_le (s:={k | Burns G k}) ex)
  have atCap : Burns G (burning G) := Nat.sInf_mem (s:={k | Burns G k}) ⟨k,ex⟩
  have lb := (burns_iff_square hn conn F).mp atCap
  change k≤burning G
  exact Nat.succ_le_iff.mpr (Nat.sqrt_lt'.mpr (by omega))

#print axioms burns_iff_square
#print axioms burning_exact
end PathBurningExact
