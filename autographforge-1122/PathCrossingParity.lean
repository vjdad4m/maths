import ParityOrder
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Every interior vertex of a polygonal path contributes twice to the
horizontal parity equation. Only the ends remain. -/
namespace ParitySegments
open PlanarCertificates
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

variable {V : Type*}

def segments : List V → List (V×V)
  | a::b::rs => (a,b)::segments (b::rs)
  | _ => []

def sumOn {A : Type*} (L : List A) (f : A→F) : F := (L.map f).sum

@[simp] theorem sumOn_nil {A : Type*} (f : A→F) : sumOn ([] : List A) f=0 := rfl
@[simp] theorem sumOn_cons {A : Type*} (a : A) (xs : List A) (f : A→F) :
    sumOn (a::xs) f=f a+sumOn xs f := rfl

theorem dup (x : F) : x+x=0 := by
  have two : (2:F)=0 := by decide
  rw [←two_mul,two,zero_mul]

theorem sumOn_add {A : Type*} (L : List A) (f g : A→F) :
    sumOn L (fun x=>f x+g x)=sumOn L f+sumOn L g := by
  induction L with
  | nil => simp
  | cons a xs ih => simp only [sumOn_cons,ih]; ac_rfl

theorem sumOn_congr {A : Type*} (L : List A) {f g : A→F}
    (h : ∀ a∈L,f a=g a) : sumOn L f=sumOn L g := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOn_cons,sumOn_cons,h a (List.mem_cons_self ..),ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))]

theorem sumOn_eq_zero {A : Type*} (L : List A) {f : A→F} (h : ∀ a∈L,f a=0) :
    sumOn L f=0 := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOn_cons,h a (List.mem_cons_self ..),ih (fun u hu=>h u (List.mem_cons_of_mem _ hu)),add_zero]

theorem sumOn_swap {A B : Type*} (L : List A) (K : List B) (f : A→B→F) :
    sumOn L (fun a=>sumOn K (f a))=sumOn K (fun b=>sumOn L (fun a=>f a b)) := by
  induction L with
  | nil => exact (sumOn_eq_zero K (fun b _=>rfl)).symm
  | cons a xs ih => simp only [sumOn_cons,sumOn_add,ih]

theorem path_endpoint_sum (P : List V) (f : V→F) {a b : V}
    (sa : P.head?=some a) (sb : P.getLast?=some b) :
    sumOn (segments P) (fun e=>f e.1+f e.2)=f a+f b := by
  induction P generalizing a b with
  | nil => simp at sa
  | cons u us ih =>
    have e : u=a := Option.some.inj sa
    subst a
    cases us with
    | nil =>
      have e : u=b := Option.some.inj sb
      subst b
      exact (dup _).symm
    | cons v k =>
      have bLast : (v::k).getLast?=some b := by simpa using sb
      rw [segments,sumOn_cons,ih (a:=v) (b:=b) rfl bLast]
      rw [add_assoc,←add_assoc (f v) (f v) (f b),dup,zero_add]

def pathTerm (p : V→Point) (A : List V) (a : V) : F :=
  sumOn (segments A) (fun e=>term (p e.1) (p e.2) (p a))

theorem independent_paths (G : SimpleGraph V) (p : V→Point)
    (inj : Function.Injective (fun i=>(p i).1))
    (no : PlanarPerturbation.Independent G p)
    (A B : List V) {a a' b b' : V}
    (a0 : A.head?=some a) (a1 : A.getLast?=some a')
    (b0 : B.head?=some b) (b1 : B.getLast?=some b')
    (adA : ∀ e∈segments A,G.Adj e.1 e.2)
    (adB : ∀ f∈segments B,G.Adj f.1 f.2)
    (sep : ∀ e∈segments A,∀ f∈segments B,e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2) :
    (pathTerm p A b + pathTerm p A b') +
    (pathTerm p B a + pathTerm p B a') +
    ((orderTerm (p b) (p a)+orderTerm (p b') (p a))+
     (orderTerm (p b) (p a')+orderTerm (p b') (p a')))=0 := by
  let L := segments A
  let K := segments B
  let x (e f : V×V) := term (p e.1) (p e.2) (p f.1)+term (p e.1) (p e.2) (p f.2)
  let y (e f : V×V) := term (p f.1) (p f.2) (p e.1)+term (p f.1) (p f.2) (p e.2)
  let z (e f : V×V) :=
    (orderTerm (p f.1) (p e.1)+orderTerm (p f.2) (p e.1))+
    (orderTerm (p f.1) (p e.2)+orderTerm (p f.2) (p e.2))
  have ne {u v : V} (h : u≠v) : (p u).1≠(p v).1 := fun q=>h (inj q)
  have pair (e : V×V) (he : e∈L) (f : V×V) (hf : f∈K) : x e f + y e f + z e f = 0 := by
    obtain ⟨AC,AD,BC,BD⟩ := sep e he f hf
    have d := independent_pair (p e.1) (p e.2) (p f.1) (p f.2) (ne (adA e he).ne) (ne (adB f hf).ne)
      (ne AC) (ne AD) (ne BC) (ne BD) (no _ _ _ _ (adA e he) (adB f hf) AC AD BC BD)
    rw [inter_order _ _ _ (ne AC.symm) (ne AD.symm),
      inter_order _ _ _ (ne BC.symm) (ne BD.symm)] at d
    simpa [x,y,z,add_assoc] using d
  have allpairs : sumOn L (fun e=>sumOn K (fun f=>x e f+y e f+z e f))=0 :=
    sumOn_eq_zero L fun e he=>sumOn_eq_zero K (pair e he)
  simp only [sumOn_add] at allpairs
  have X : sumOn L (fun e=>sumOn K (x e))=pathTerm p A b+pathTerm p A b' := by
    unfold pathTerm
    calc
      _ = sumOn L (fun e=>term (p e.1) (p e.2) (p b)+term (p e.1) (p e.2) (p b')) :=
        sumOn_congr L fun e _=>path_endpoint_sum B (fun v=>term (p e.1) (p e.2) (p v)) b0 b1
      _ = _ := sumOn_add L _ _
  have Y : sumOn L (fun e=>sumOn K (y e))=pathTerm p B a+pathTerm p B a' := by
    unfold pathTerm
    rw [sumOn_swap]
    calc
      _ = sumOn K (fun e=>term (p e.1) (p e.2) (p a)+term (p e.1) (p e.2) (p a')) :=
        sumOn_congr K fun e _=>path_endpoint_sum A (fun v=>term (p e.1) (p e.2) (p v)) a0 a1
      _ = _ := sumOn_add K _ _
  let f (v : V) := orderTerm (p b) (p v)+orderTerm (p b') (p v)
  have Z : sumOn L (fun e=>sumOn K (z e))=f a+f a' := by
    calc
      _ = sumOn L (fun e=>f e.1+f e.2) := by
        apply sumOn_congr
        intro e _
        unfold z
        rw [sumOn_add]
        have v := path_endpoint_sum B (fun v=>orderTerm (p v) (p e.1)) b0 b1
        have w := path_endpoint_sum B (fun v=>orderTerm (p v) (p e.2)) b0 b1
        rw [show K=segments B from rfl,v,w]
      _ = _ := path_endpoint_sum A f a0 a1
  rw [X,Y,Z] at allpairs
  exact allpairs

#print axioms independent_paths
end
end ParitySegments
