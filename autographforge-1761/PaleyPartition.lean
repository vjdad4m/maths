import PaleyCrossObstruction

namespace PaleySeventeen
open Finset SimpleGraph
set_option maxHeartbeats 12000000

def fiber {T : Finset V} {L : Type*} [DecidableEq L] (f : T→L) (x : L) : Finset T :=
  univ.filter fun v=>f v=x

theorem no_balanced_partition {T : Finset V} {L : Type*} [DecidableEq L] (f : T→L)
    (size : 6≤T.card)
    (same : ∀ u v : T,G.Adj u.val v.val → f u=f v)
    (balanced : ∀ x : T,(fiber f (f x)).card≤(T.card+1)/2) : False := by
  have cross (u v : T) (ne : f u≠f v) : anti u.val v.val :=
    ⟨fun eq=>ne (congrArg f (Subtype.ext eq)),fun e=>ne (same u v e)⟩
  have small (p : L) : (fiber f p).card≤2 := by
    by_contra! big
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
    have e : f a=p := (mem_filter.mp ha).2
    have lim : (fiber f p).card≤(T.card+1)/2 := e ▸ balanced a
    let O := (univ : Finset T) \ fiber f p
    have sum := card_sdiff_add_card_eq_card (subset_univ (fiber f p))
    rw [card_univ,Fintype.card_coe] at sum
    have outside : O.card+(fiber f p).card=T.card := sum
    have cap := triple_anti_cap a.val b.val c.val
      (fun z=>ab (Subtype.ext z)) (fun z=>ac (Subtype.ext z)) (fun z=>bc (Subtype.ext z))
    have part : O.image Subtype.val⊆tripleAnti a.val b.val c.val := by
      intro v hv
      obtain ⟨w,wo,rfl⟩ := mem_image.mp hv
      have neq : f w≠p := fun e=>(mem_sdiff.mp wo).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact ⟨cross a w (by rwa [e,ne_comm]),
        cross b w (by rw [(mem_filter.mp hb).2,ne_comm]; exact neq),
        cross c w (by rw [(mem_filter.mp hc).2,ne_comm]; exact neq)⟩
    have cO := (card_le_card part).trans cap
    rw [card_image_of_injective _ Subtype.val_injective] at cO
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<T.card by omega)
  let a : T := ⟨u,hu⟩
  let X := fiber f (f a)
  have x2 : X.card≤2 := small _
  have nT : (univ : Finset T).card=T.card := by rw [card_univ,Fintype.card_coe]
  have outsideX : ∃ b : T,b∉X := by
    by_contra! all
    have eq : X=univ := eq_univ_of_forall all
    rw [eq,nT] at x2
    omega
  obtain ⟨b,bx⟩ := outsideX
  have ba : f b≠f a := fun eq=>bx (mem_filter.mpr ⟨mem_univ _,eq⟩)
  let Y := fiber f (f b)
  have y2 : Y.card≤2 := small _
  have outsideXY : ∃ c : T,c∉X∪Y := by
    by_contra! all
    have eq : X∪Y=univ := eq_univ_of_forall all
    have lim := card_union_le X Y
    rw [eq,nT] at lim
    omega
  obtain ⟨c,cxy⟩ := outsideXY
  have ca : f c≠f a := fun eq=>cxy (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,eq⟩)))
  have cb : f c≠f b := fun eq=>cxy (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,eq⟩)))
  let Z := fiber f (f c)
  have z2 : Z.card≤2 := small _
  have all : X∪Y∪Z=univ := by
    apply eq_univ_of_forall
    intro d
    by_contra outside
    have da : f d≠f a := fun eq=>outside (mem_union.mpr
      (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,eq⟩)))))
    have db : f d≠f b := fun eq=>outside (mem_union.mpr
      (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,eq⟩)))))
    have dc : f d≠f c := fun eq=>outside (mem_union.mpr
      (Or.inr (mem_filter.mpr ⟨mem_univ _,eq⟩)))
    exact no_four_anti a.val b.val c.val d.val (cross a b ba.symm) (cross a c ca.symm)
      (cross a d da.symm) (cross b c cb.symm) (cross b d db.symm) (cross c d dc.symm)
  have sum : T.card≤X.card+Y.card+Z.card := by
    have l := card_union_le (X∪Y) Z
    rw [all,nT] at l
    have r := card_union_le X Y
    omega
  obtain ⟨x,x',hx,hx',xne⟩ := one_lt_card_iff.mp (show 1<X.card by omega)
  obtain ⟨y,y',hy,hy',yne⟩ := one_lt_card_iff.mp (show 1<Y.card by omega)
  obtain ⟨z,z',hz,hz',zne⟩ := one_lt_card_iff.mp (show 1<Z.card by omega)
  have XY (u : T) (hu : u∈X) (v : T) (hv : v∈Y) : anti u.val v.val := by
    apply cross u v
    rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2]
    exact ba.symm
  have XZ (u : T) (hu : u∈X) (v : T) (hv : v∈Z) : anti u.val v.val := by
    apply cross u v
    rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2]
    exact ca.symm
  have YZ (u : T) (hu : u∈Y) (v : T) (hv : v∈Z) : anti u.val v.val := by
    apply cross u v
    rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2]
    exact cb.symm
  exact no_three_pairs x.val x'.val y.val y'.val z.val z'.val
    (fun e=>xne (Subtype.ext e)) (fun e=>yne (Subtype.ext e)) (fun e=>zne (Subtype.ext e))
    (XY x hx y hy) (XY x hx y' hy') (XZ x hx z hz) (XZ x hx z' hz')
    (XY x' hx' y hy) (XY x' hx' y' hy') (XZ x' hx' z hz) (XZ x' hx' z' hz')
    (YZ y hy z hz) (YZ y hy z' hz') (YZ y' hy' z hz) (YZ y' hy' z' hz')

#print axioms no_balanced_partition
end PaleySeventeen
