import SevenBranch
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace CubicAttachment
namespace SevenBranch
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

private theorem ordinary_pair {port : W}
    (deg : ∀ a,H.degree a=if a=port then 2 else 3) :
    ∃ x y,H.Adj x y ∧ H.degree x=3 ∧ H.degree y=3 := by
  have K : (H.neighborFinset port).Nonempty := by
    apply card_pos.mp
    rw [card_neighborFinset_eq_degree,deg,if_pos rfl]
    decide
  obtain ⟨u,uh⟩ := K
  have e := (H.mem_neighborFinset port u).mp uh
  have ne := e.ne.symm
  have du : H.degree u=3 := by rw [deg,if_neg ne]
  have C : ((H.neighborFinset u).erase port).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ((H.mem_neighborFinset u port).mpr e.symm),
      card_neighborFinset_eq_degree,du]
    decide
  obtain ⟨v,vh⟩ := C
  have ev := (H.mem_neighborFinset u v).mp (mem_erase.mp vh).2
  have dv := (mem_erase.mp vh).1
  exact ⟨u,v,ev,du,by rw [deg,if_neg dv]⟩

private theorem three_neighbors {x y : W} (xy : H.Adj x y) (dx : H.degree x=3) :
    ∃ a b, H.neighborFinset x={y,a,b} := by
  have c : ((H.neighborFinset x).erase y).card=2 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset x y).mpr xy),card_neighborFinset_eq_degree,dx]
  obtain ⟨a,b,_,e⟩ := card_eq_two.mp c
  exact ⟨a,b,by rw [←e,insert_erase ((H.mem_neighborFinset x y).mpr xy)]⟩

theorem normalize_seven (size : Fintype.card W=7)
    (tri : ∀ x y z,H.Adj x y → H.Adj x z → ¬H.Adj y z)
    (profile : ∃ port : W,∀ a,H.degree a=if a=port then 2 else 3) :
    Nonempty (H ≃g Prisms.p0.G) := by
  classical
  obtain ⟨q,hq⟩ := profile
  obtain ⟨x,y,xy,dx,dy⟩ := ordinary_pair H hq
  obtain ⟨a,b,na⟩ := three_neighbors H xy dx
  obtain ⟨c,d,nb⟩ := three_neighbors H xy.symm dy
  let A := H.neighborFinset x
  let B := H.neighborFinset y
  have Ya : y∈A := (H.mem_neighborFinset x y).mpr xy
  have Xb : x∈B := (H.mem_neighborFinset y x).mpr xy.symm
  have Aa : a∈A := by rw [show A={y,a,b} from na]; simp
  have Ab : b∈A := by rw [show A={y,a,b} from na]; simp
  have Bc : c∈B := by rw [show B={x,c,d} from nb]; simp
  have Bd : d∈B := by rw [show B={x,c,d} from nb]; simp
  have disc : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t ht hs
    exact tri x y t xy ((H.mem_neighborFinset x t).mp ht) ((H.mem_neighborFinset y t).mp hs)
  have discr {t : W} (a : t∈A) (b : t∈B) : False := Finset.disjoint_left.mp disc a b
  have union_six : (A∪B).card=6 := by
    rw [card_union_of_disjoint disc]
    change (H.neighborFinset x).card+(H.neighborFinset y).card=6
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,dx,dy]
  have some : ∃ w : W,w∉A∪B := by
    have le : (A∪B).card < (univ : Finset W).card := by rw [union_six,card_univ,size]; decide
    obtain ⟨z,_,e⟩ := exists_mem_notMem_of_card_lt_card le
    exact ⟨z,e⟩
  obtain ⟨w,wx⟩ := some
  have wa : w∉A := fun h=>wx (mem_union_left _ h)
  have wb : w∉B := fun h=>wx (mem_union_right _ h)
  have cover : insert w (A∪B)=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem wx,union_six,card_univ,size]
  let lab : Fin 7→W := ![x,y,a,b,c,d,w]
  have surj : Function.Surjective lab := by
    intro z
    have Z : z∈insert w (A∪B) := cover.symm ▸ mem_univ z
    rcases mem_insert.mp Z with rfl|e
    · exact ⟨6,rfl⟩
    · rcases mem_union.mp e with e|e
      · change z∈H.neighborFinset x at e
        rw [na,mem_insert,mem_insert,mem_singleton] at e
        rcases e with rfl|rfl|rfl
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      · change z∈H.neighborFinset y at e
        rw [nb,mem_insert,mem_insert,mem_singleton] at e
        rcases e with rfl|rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨4,rfl⟩
        · exact ⟨5,rfl⟩
  let E : Fin 7 ≃ W := Fintype.equivOfCardEq (by simp [size])
  have inj : Function.Injective lab := by
    have surj' := E.symm.surjective.comp surj
    have inj' := Finite.injective_iff_surjective.mpr surj'
    exact fun _ _ e=>inj' (congrArg E.symm e)
  let L : Fin 7 ≃ W := Equiv.ofBijective lab ⟨inj,surj⟩
  have xa := (H.mem_neighborFinset x a).mp Aa
  have xb := (H.mem_neighborFinset x b).mp Ab
  have yc := (H.mem_neighborFinset y c).mp Bc
  have yd := (H.mem_neighborFinset y d).mp Bd
  have xa' := xa.symm
  have xb' := xb.symm
  have yc' := yc.symm
  have yd' := yd.symm
  have xy' := xy.symm
  have zxc : ¬H.Adj x c := fun e=>discr ((H.mem_neighborFinset x c).mpr e) Bc
  have zxd : ¬H.Adj x d := fun e=>discr ((H.mem_neighborFinset x d).mpr e) Bd
  have zya : ¬H.Adj y a := fun e=>discr Aa ((H.mem_neighborFinset y a).mpr e)
  have zyb : ¬H.Adj y b := fun e=>discr Ab ((H.mem_neighborFinset y b).mpr e)
  have zxw : ¬H.Adj x w := fun e=>wa ((H.mem_neighborFinset x w).mpr e)
  have zyw : ¬H.Adj y w := fun e=>wb ((H.mem_neighborFinset y w).mpr e)
  have zab : ¬H.Adj a b := tri x a b xa xb
  have zcd : ¬H.Adj c d := tri y c d yc yd
  have zxc' : ¬H.Adj c x := fun e=>zxc e.symm
  have zxd' : ¬H.Adj d x := fun e=>zxd e.symm
  have zya' : ¬H.Adj a y := fun e=>zya e.symm
  have zyb' : ¬H.Adj b y := fun e=>zyb e.symm
  have zxw' : ¬H.Adj w x := fun e=>zxw e.symm
  have zyw' : ¬H.Adj w y := fun e=>zyw e.symm
  have zab' : ¬H.Adj b a := fun e=>zab e.symm
  have zcd' : ¬H.Adj d c := fun e=>zcd e.symm
  let bits : Fin 8→Bool := ![decide (H.Adj a c),decide (H.Adj a d),decide (H.Adj b c),
    decide (H.Adj b d),decide (H.Adj a w),decide (H.Adj b w),decide (H.Adj c w),decide (H.Adj d w)]
  have check (i j : Fin 7) : H.Adj (lab i) (lab j) ↔ (Model bits).Adj i j := by
    fin_cases i <;> fin_cases j <;>
      simp [lab,Model,bitModel,bits,xy,xy',xa,xa',xb,xb',yc,yc',yd,yd',
        zxc,zxc',zxd,zxd',zya,zya',zyb,zyb',zxw,zxw',zyw,zyw',zab,zab',zcd,zcd'] <;>
      exact H.adj_comm _ _
  let I : Model bits ≃g H := ⟨L,by intro i j; exact check i j⟩
  have degrees (i : Fin 7) : (Model bits).degree i=H.degree (lab i) := by
    rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
    let Y : (Model bits).neighborSet i ≃ H.neighborSet (lab i) :=
      { toFun := fun v=>⟨lab v.val,(check i v.val).mpr v.prop⟩
        invFun := fun v=>⟨L.symm v.val,(check i (L.symm v.val)).mp (by
          change H.Adj (lab i) (L (L.symm v.val))
          rw [L.apply_symm_apply]
          exact v.prop)⟩
        left_inv := fun v=>Subtype.ext (L.symm_apply_apply v.val)
        right_inv := fun v=>Subtype.ext (L.apply_symm_apply v.val) }
    exact Fintype.card_congr Y
  have good : Good bits := by
    refine ⟨⟨L.symm q,?_⟩,?_⟩
    · intro i
      rw [degrees,hq]
      have e : lab i=q ↔ i=L.symm q := by
        change L i=q ↔ i=L.symm q
        exact L.eq_symm_apply.symm
      simp only [e]
    · intro i j k e f g
      exact tri (lab i) (lab j) (lab k) ((check i j).mpr e) ((check i k).mpr f) ((check j k).mpr g)
  obtain ⟨iso⟩ := model_iso good
  exact ⟨I.symm.trans iso⟩

#print axioms normalize_seven
end SevenBranch
end CubicAttachment
