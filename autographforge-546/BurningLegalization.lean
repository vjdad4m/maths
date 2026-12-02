import BurningUpper
import Mathlib.Order.Lattice.Nat

/-! Any ball-cover burning plan can be made legal without increasing
its duration. Keep the longest legal prefix among all covers. -/
namespace BurningForts
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {V : Type*}

def CoverPlan (G : SimpleGraph V) {b : ℕ} (f : Fin b→V) : Prop :=
  ∀ v,∃ i : Fin b,G.dist v (f i)≤b-1-i.val

def LegalPrefix (G : SimpleGraph V) {b : ℕ} (f : Fin b→V) (p : ℕ) : Prop :=
  ∀ i j : Fin b,i.val<j.val → j.val<p → j.val-i.val≤G.dist (f i) (f j)

theorem legalize (G : SimpleGraph V) (conn : G.Connected) {b : ℕ} {f : Fin b→V}
    (h : CoverPlan G f) :
    ∃ c≤b,∃ g : Fin c→V,CoverPlan G g ∧ LegalPrefix G g c := by
  classical
  let A : Set ℕ := {p | p≤b ∧ ∃ g : Fin b→V,CoverPlan G g ∧ LegalPrefix G g p}
  have z : 0∈A := ⟨Nat.zero_le _,f,h,fun _ _ _ l=>False.elim (Nat.not_lt_zero _ l)⟩
  have bounded : BddAbove A := ⟨b,fun _ hp=>hp.1⟩
  have maxA : sSup A∈A := Nat.sSup_mem (s:=A) ⟨0,z⟩ bounded
  let p := sSup A
  obtain ⟨leB,g,cover,pref⟩ := maxA
  by_cases full : p=b
  · refine ⟨b,le_rfl,g,cover,?_⟩
    intro i j ij jb
    exact pref i j ij (by change j.val<p; omega)
  have ltB : p<b := lt_of_le_of_ne leB full
  let i : Fin b := ⟨p,ltB⟩
  have cannot : p+1∉A := fun hp=> by
    have H := le_csSup bounded hp
    change p+1≤p at H
    omega
  have extend (g' : Fin b→V) (pref' : LegalPrefix G g' p)
      (can : ∀ j : Fin b,j.val<p → p-j.val≤G.dist (g' j) (g' i)) :
      LegalPrefix G g' (p+1) := by
    intro x y xy yp
    by_cases yy : y.val=p
    · have eq : y=i := Fin.ext yy
      subst y
      exact can x xy
    · exact pref' x y xy (by omega)
  have old_not : ¬∀ j : Fin b,j.val<p → p-j.val≤G.dist (g j) (g i) := by
    intro can
    exact cannot ⟨by omega,g,cover,extend g pref can⟩
  push Not at old_not
  obtain ⟨a,ap,near⟩ := old_not
  have ai : a≠i := fun E=> (Nat.ne_of_lt ap) (congrArg Fin.val E)
  by_cases exists_next : ∃ v,∀ j : Fin b,j.val<p → p-j.val≤G.dist (g j) v
  · obtain ⟨v,hv⟩ := exists_next
    let g' (j : Fin b) := if j=i then v else g j
    have old (j : Fin b) (jp : j.val<p) : g' j=g j := by
      have ne : j≠i := fun E=> (Nat.ne_of_lt jp) (congrArg Fin.val E)
      exact if_neg ne
    have new : g' i=v := if_pos rfl
    have P : LegalPrefix G g' p := by
      intro x y xy yp
      rw [old x (xy.trans yp),old y yp]
      exact pref x y xy yp
    have C : CoverPlan G g' := by
      intro u
      obtain ⟨j,hj⟩ := cover u
      by_cases ji : j=i
      · subst j
        refine ⟨a,?_⟩
        rw [old a ap]
        have e : G.dist (g i) (g a)=G.dist (g a) (g i) := dist_comm
        have L : G.dist u (g a)≤G.dist u (g i)+G.dist (g i) (g a) := conn.dist_triangle
        rw [e] at L
        change G.dist u (g i)≤b-1-p at hj
        omega
      · exact ⟨j,by simpa only [g',if_neg ji] using hj⟩
    exact False.elim (cannot ⟨by omega,g',C,extend g' P (fun j jp=>by rw [old j jp,new]; exact hv j jp)⟩)
  · push Not at exists_next
    let lift (j : Fin p) : Fin b := ⟨j.val,j.isLt.trans_le leB⟩
    let g' := g ∘ lift
    refine ⟨p,leB,g',?_,?_⟩
    · intro u
      obtain ⟨j,jp,near⟩ := exists_next u
      let q : Fin p := ⟨j.val,jp⟩
      have eq : lift q=j := Fin.ext rfl
      refine ⟨q,?_⟩
      change G.dist u (g (lift q))≤p-1-j.val
      rw [eq,show G.dist u (g j)=G.dist (g j) u from dist_comm]
      omega
    · intro a b ab bp
      exact pref (lift a) (lift b) ab bp

theorem legalize_edist (G : SimpleGraph V) (conn : G.Connected) {b : ℕ}
    (h : BurningUpper.BurnsIn G b) :
    ∃ c≤b,∃ g : Fin c→V,CoverPlan G g ∧ LegalPrefix G g c := by
  obtain ⟨f,h⟩ := h
  apply legalize G conn (f:=f)
  intro x
  obtain ⟨i,E⟩ := h x
  refine ⟨i,?_⟩
  rw [←(conn x (f i)).coe_dist_eq_edist] at E
  exact_mod_cast E

def BurnsLegallyIn (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ g : Fin b→V,CoverPlan G g ∧ LegalPrefix G g b

noncomputable def legalBurning (G : SimpleGraph V) : ℕ :=
  sInf {c | BurnsLegallyIn G c}

theorem legal_schedule_burns (G : SimpleGraph V) (conn : G.Connected) {b : ℕ}
    (h : BurnsLegallyIn G b) : BurningUpper.BurnsIn G b := by
  obtain ⟨f,hC,_⟩ := h
  refine ⟨f,fun v=>?_⟩
  obtain ⟨i,H⟩ := hC v
  refine ⟨i,?_⟩
  rw [←(conn v (f i)).coe_dist_eq_edist]
  exact_mod_cast H

theorem equal_burning (G : SimpleGraph V) (conn : G.Connected)
    (exists_cover : ∃ c, BurningUpper.BurnsIn G c) :
    legalBurning G = BurningUpper.burning G := by
  have B : BurningUpper.BurnsIn G (BurningUpper.burning G) :=
    Nat.sInf_mem (s:={n | BurningUpper.BurnsIn G n}) exists_cover
  obtain ⟨c,le,f,hC,hL⟩ := legalize_edist G conn B
  have C : BurnsLegallyIn G c := ⟨f,hC,hL⟩
  have exist : ∃ n,BurnsLegallyIn G n := ⟨c,C⟩
  have L : BurnsLegallyIn G (legalBurning G) :=
    Nat.sInf_mem (s:={n | BurnsLegallyIn G n}) exist
  exact le_antisymm ((Nat.sInf_le (s:={n | BurnsLegallyIn G n}) C).trans le)
    (Nat.sInf_le (s:={n | BurningUpper.BurnsIn G n}) (legal_schedule_burns G conn L))

#print axioms legalize_edist
#print axioms equal_burning
end BurningForts
