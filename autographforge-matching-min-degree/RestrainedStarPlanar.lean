import RestrainedOrderChordal
import Mathlib.Data.Fintype.EquivFin

namespace MaximumMatchingAugment.RestrainedOrderExact
open SimpleGraph Finset BookTail
open scoped unitInterval
open private only_contact from RestrainedOrderExact
open private segment_injective from BookTail
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def ix (v : V) : ℕ := (Fintype.equivFin V v).val
private theorem ix_inj : Function.Injective (ix : V→ℕ) :=
  fun _ _ h=>(Fintype.equivFin V).injective (Fin.ext h)

private def leader (a b : V) : Prop :=
  G.Adj a b ∧ (1<G.degree b ∨ (G.degree b≤1 ∧ ix b < ix a))

private def hasLeader (a : V) : Prop := G.degree a≤1 ∧ ∃ b,leader G a b

private noncomputable def center (a : V) : V := by
  classical
  exact if h : hasLeader G a then Classical.choose h.2 else a

private theorem center_at {a b : V} (small : G.degree a≤1) (L : leader G a b) :
    center G a=b := by
  have P : hasLeader G a := ⟨small,b,L⟩
  have C := Classical.choose_spec P.2
  rw [center,dif_pos P]
  exact only_contact G small L.1 _ C.1

private theorem center_self {a : V} (h : ¬hasLeader G a) : center G a=a := by
  simp [center,h]

private theorem oriented_star (flat : EndsInLeaf G) {a b : V} (e : G.Adj a b) :
    (center G a=a ∧ center G b=a) ∨ (center G b=b ∧ center G a=b) := by
  classical
  by_cases aLow : G.degree a≤1
  · by_cases bLow : G.degree b≤1
    · rcases lt_or_gt_of_ne (ix_inj.ne e.ne) with l|l
      · have na : ¬hasLeader G a := by
          rintro ⟨_,q,h⟩
          have z := only_contact G aLow e q h.1
          subst q
          exact h.2.elim (not_lt_of_ge bLow) (fun h=>not_lt_of_ge l.le h.2)
        exact .inl ⟨center_self G na,center_at G bLow ⟨e.symm,.inr ⟨aLow,l⟩⟩⟩
      · have nb : ¬hasLeader G b := by
          rintro ⟨_,q,h⟩
          have z := only_contact G bLow e.symm q h.1
          subst q
          exact h.2.elim (not_lt_of_ge aLow) (fun h=>not_lt_of_ge l.le h.2)
        exact .inr ⟨center_self G nb,center_at G aLow ⟨e,.inr ⟨bLow,l⟩⟩⟩
    · exact .inr ⟨center_self G (fun h=>bLow h.1),
        center_at G aLow ⟨e,.inl (lt_of_not_ge bLow)⟩⟩
  · have bLow := (flat a b e).resolve_left aLow
    exact .inl ⟨center_self G (fun h=>aLow h.1),
      center_at G bLow ⟨e.symm,.inl (lt_of_not_ge aLow)⟩⟩

private noncomputable def band (a : V) : ℕ := ix (center G a)
private noncomputable def base (a : V) : ℝ := 2*(band G a : ℝ)
private noncomputable def hgt (a : V) : ℝ := (ix a : ℝ)+1

private theorem hgt_pos (a : V) : 0<hgt a := by unfold hgt; positivity
private theorem hgt_inj : Function.Injective (hgt : V→ℝ) := by
  intro a b eq
  apply ix_inj
  have q : (ix a:ℝ)=ix b := by unfold hgt at eq; linarith
  exact_mod_cast q

private noncomputable def pos (a : V) : Plane :=
  if center G a=a then (base G a,0) else (base G a+1,hgt a)

private theorem pos_inj : Function.Injective (pos G) := by
  intro a b eq
  by_cases a0 : center G a=a <;> by_cases b0 : center G b=b
  · have E := congrArg Prod.fst eq
    simp [pos,a0,b0,base,band] at E
    apply ix_inj
    exact_mod_cast E
  · have E := congrArg Prod.snd eq
    simp [pos,a0,b0] at E
    have q := hgt_pos b
    linarith
  · have E := congrArg Prod.snd eq
    simp [pos,a0,b0] at E
    have q := hgt_pos a
    linarith
  · apply hgt_inj
    simpa [pos,a0,b0] using congrArg Prod.snd eq

private theorem same_base {a b : V} (h : center G a=center G b) :
    base G a=base G b := by simp [base,band,h]

private theorem pos_bounds (a : V) :
    base G a≤(pos G a).1 ∧ (pos G a).1≤base G a+1 := by
  unfold pos
  split <;> dsimp <;> constructor <;> linarith

private theorem band_gap {a b : V} (l : band G a<band G b) :
    base G a+1<base G b := by
  unfold base
  have h : 2*band G a+1<2*band G b := by omega
  exact_mod_cast h

private def SamePair (a b c d : V) : Prop := (a=c ∧ b=d) ∨ (a=d ∧ b=c)

private theorem classify (flat : EndsInLeaf G) {a b : V} (e : G.Adj a b)
    {t : ℝ} (t0 : 0<t) (t1 : t<1) :
    let q := mix (pos G a) (pos G b) t
    ∃ c v, SamePair a b c v ∧ center G c=c ∧ center G v=c ∧
      base G c<q.1 ∧ q.1<base G c+1 ∧ q.2=(q.1-base G c)*hgt v := by
  dsimp only
  rcases oriented_star G flat e with ⟨ca,cb⟩|⟨cb,ca⟩
  · have nb : center G b≠b := by rw [cb]; exact e.ne
    refine ⟨a,b,.inl ⟨rfl,rfl⟩,ca,cb,?_⟩
    have eq := same_base G (ca.trans cb.symm)
    simp only [pos,ca,nb,if_true,if_false,mix,Prod.fst,Prod.snd,←eq]
    exact ⟨by linarith,by linarith,by ring⟩
  · have na : center G a≠a := by rw [ca]; exact e.ne.symm
    refine ⟨b,a,.inr ⟨rfl,rfl⟩,cb,ca,?_⟩
    have eq := same_base G (cb.trans ca.symm)
    simp only [pos,cb,na,if_true,if_false,mix,Prod.fst,Prod.snd,←eq]
    exact ⟨by linarith,by linarith,by ring⟩

noncomputable def starDrawing (flat : EndsInLeaf G) : PlaneDrawing G where
  pos := pos G
  pos_injective := pos_inj G
  arc a b _ := segmentPath (pos G a) (pos G b)
  embedded a b e := ((segmentPath _ _).continuous.isClosedEmbedding
    (segment_injective (fun h=>e.ne (pos_inj G h)))).isEmbedding
  reverse_arc := by
    intro x y _
    apply Path.ext
    funext t
    change mix (pos G y) (pos G x) t = mix (pos G x) (pos G y) (1-(t:ℝ))
    apply Prod.ext <;> dsimp [mix] <;> ring
  avoids_vertex := by
    intro a b e x t t0 t1 meet
    have H := classify G flat e t0 t1
    dsimp only at H
    change mix (pos G a) (pos G b) t=pos G x at meet
    rw [meet] at H
    obtain ⟨c,_,_,_,_,lo,hi,_⟩ := H
    have ⟨X,Y⟩ := pos_bounds G x
    rcases lt_trichotomy (band G x) (band G c) with l|eq|l
    · have h := band_gap G l
      linarith
    · have h : base G x=base G c := by simp [base,eq]
      by_cases z : center G x=x
      · simp [pos,z,h] at lo
      · simp [pos,z,h] at hi
    · have h := band_gap G l
      linarith
  interiors := by
    intro a b x y e f t s t0 t1 s0 s1 meet
    have H := classify G flat e t0 t1
    have J := classify G flat f s0 s1
    dsimp only at H J
    change mix (pos G a) (pos G b) t=mix (pos G x) (pos G y) s at meet
    rw [←meet] at J
    obtain ⟨c,v,ab,cc,vc,lo,hi,L⟩ := H
    obtain ⟨d,w,xy,dd,wd,lo',hi',M⟩ := J
    have en : band G c=band G d := by
      rcases lt_trichotomy (band G c) (band G d) with l|l|l
      · have h := band_gap G l
        linarith
      · exact l
      · have h := band_gap G l
        linarith
    have cd : c=d := by
      apply ix_inj
      simpa [band,cc,dd] using en
    rw [←cd] at xy M
    have nz : (mix (pos G a) (pos G b) t).1-base G c≠0 := by linarith
    have vw : v=w := hgt_inj (mul_left_cancel₀ nz (L.symm.trans M))
    rw [←vw] at xy
    rcases ab with ⟨ac,bv⟩|⟨av,bc⟩ <;> rcases xy with ⟨xc,yv⟩|⟨xv,yc⟩
    · exact Or.inl ⟨ac.trans xc.symm,bv.trans yv.symm⟩
    · exact Or.inr ⟨ac.trans yc.symm,bv.trans xv.symm⟩
    · exact Or.inr ⟨av.trans yv.symm,bc.trans xc.symm⟩
    · exact Or.inl ⟨av.trans xv.symm,bc.trans yc.symm⟩

theorem planar (flat : EndsInLeaf G) : BookTail.Planar G := ⟨starDrawing G flat⟩

theorem rows5287_through_5300
    (order : NonplanarRestrainedOrder.number G=Fintype.card V) :
    G.Colorable 2 ∧ BookTail.Chordal G ∧ BookTail.Planar G ∧ G.CliqueFree 4 ∧
      (∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c) ∧
      ¬∃ f : Fin 4 ↪ V,∀ a b,G.Adj (f a) (f b) ↔ (pathGraph 4).Adj a b := by
  have E := (order_iff G).mp order
  exact ⟨bipartite G E,chordal G E,planar G E,k4free G E,triangle_free G E,cograph G E⟩

#print axioms rows5287_through_5300
#print axioms planar
end MaximumMatchingAugment.RestrainedOrderExact
