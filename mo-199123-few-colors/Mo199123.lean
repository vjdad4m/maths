import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring


/-! A small color vertex cover gives a connected spanning union of two stars. -/
namespace FewColors
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (col : V→V→K) (sym : ∀ a b,col a b=col b a)

def paint (I : Finset K) : SimpleGraph V where
  Adj a b := a≠b ∧ col a b∈I
  symm := ⟨fun a b ⟨ne,h⟩=>⟨ne.symm,sym a b ▸ h⟩⟩
  loopless := ⟨fun _a ⟨ne,_⟩=>ne rfl⟩

def Good (m : ℕ) : Prop :=
  ∃ I : Finset K,I.card≤m ∧ (paint col sym I).Preconnected

def palettePairs (a b : V) : Finset (Finset K) :=
  (((univ : Finset V).erase a).erase b).image (fun v=>{col a v,col b v})

def Packed (T : Finset (Finset K)) : Prop :=
  ∀ x∈T,∀ y∈T,x≠y → Disjoint x y

theorem packed_touch_max (E : Finset (Finset K)) (ne : ∀ e∈E,e.Nonempty) :
    ∃ T : Finset (Finset K),T⊆E ∧ Packed T ∧ ∀ e∈E,∃ x∈T,¬Disjoint e x := by
  classical
  let L := E.powerset.filter Packed
  have empty : (∅ : Finset (Finset K))∈L := by simp [L,Packed]
  obtain ⟨T,ht,big⟩ := L.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨htE,pack⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp htE
  refine ⟨T,sub,pack,?_⟩
  intro e he
  by_contra! no
  have eout : e∉T := by
    intro hm
    obtain ⟨x,hx⟩ := ne e he
    exact Finset.disjoint_left.mp (no e hm) hx hx
  have more : Packed (insert e T) := by
    intro x hx y hy d
    rcases mem_insert.mp hx with a|a <;> rcases mem_insert.mp hy with b|b
    · exact (d (a.trans b.symm)).elim
    · rw [a]; exact no _ b
    · rw [b]; exact (no _ a).symm
    · exact pack _ a _ b d
  have B := big (insert e T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he sub),more⟩)
  rw [card_insert_of_notMem eout] at B
  omega

theorem pairSmall (a b : V) {e : Finset K} (h : e∈palettePairs col a b) :
    0<e.card ∧ e.card≤2 := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact ⟨card_pos.mpr ⟨_,mem_insert_self _ _⟩,by simpa using (card_insert_le (a:=col a v) (s:={col b v}))⟩

theorem two_star_connected {a b : V} (ne : a≠b) (T : Finset K)
    (touch : ∀ e∈palettePairs col a b,¬Disjoint e T) :
    (paint col sym (insert (col a b) T)).Preconnected := by
  let H := paint col sym (insert (col a b) T)
  have link : H.Adj a b := ⟨ne,mem_insert_self _ _⟩
  have reach (x : V) : H.Reachable a x := by
    by_cases xa : x=a
    · exact xa.symm ▸ Reachable.rfl
    by_cases xb : x=b
    · exact xb.symm ▸ link.reachable
    have ep : ({col a x,col b x}:Finset K)∈palettePairs col a b :=
      mem_image_of_mem _ (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,mem_univ _⟩⟩)
    obtain ⟨c,hc,cT⟩ := not_disjoint_iff.mp (touch _ ep)
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with h|h
    · exact (show H.Adj a x from ⟨fun q=>xa q.symm,mem_insert_of_mem (h ▸ cT)⟩).reachable
    · exact link.reachable.trans (show H.Adj b x from ⟨fun q=>xb q.symm,mem_insert_of_mem (h ▸ cT)⟩).reachable
  exact fun x y=>(reach x).symm.trans (reach y)

theorem disjoint_pair_witnesses {m : ℕ} (bad : ¬Good col sym m) {a b : V} (ne : a≠b) :
    ∃ T : Finset (Finset K),T⊆palettePairs col a b ∧ Packed T ∧ (m+1)/2≤T.card := by
  obtain ⟨T,sub,pack,touch⟩ := packed_touch_max (palettePairs col a b)
    (fun e he=>card_pos.mp (pairSmall col a b he).1)
  let C := T.biUnion id
  have hC : C.card≤2*T.card := by
    simpa [C,Nat.mul_comm] using
      (card_biUnion_le_card_mul T id 2 (fun e he=>(pairSmall col a b (sub he)).2))
  have Ctouch : ∀ e∈palettePairs col a b,¬Disjoint e C := by
    intro e he not
    obtain ⟨x,hx,nond⟩ := touch e he
    obtain ⟨c,ce,cx⟩ := not_disjoint_iff.mp nond
    exact Finset.disjoint_left.mp not ce (mem_biUnion.mpr ⟨x,hx,cx⟩)
  have conn := two_star_connected col sym ne C Ctouch
  have bound : m<(insert (col a b) C).card := by
    by_contra! h
    exact bad ⟨_,h,conn⟩
  have cc := card_insert_le (a:=col a b) (s:=C)
  exact ⟨T,sub,pack,by omega⟩

theorem pair_ensures_reach (a b : V) (I : Finset K) {e : Finset K}
    (pair : e∈palettePairs col a b) (subset : e⊆I) :
    (paint col sym I).Reachable a b := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp pair
  have av : (paint col sym I).Adj a v :=
    ⟨(mem_erase.mp (mem_erase.mp hv).2).1.symm,subset (mem_insert_self _ _)⟩
  have bv : (paint col sym I).Adj b v :=
    ⟨(mem_erase.mp hv).1.symm,subset (mem_insert_of_mem (mem_singleton_self _))⟩
  exact av.reachable.trans bv.symm.reachable

end FewColors


/-! A direct finite counting proof of the independent disjoint-pair estimate. -/
namespace FewColors
open Finset
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {K : Type*} [DecidableEq K]

noncomputable def blocked (A : Finset K) (T : Finset (Finset K)) : Finset (Finset K) := by
  classical
  exact A.powerset.filter (fun S=>∀ e∈T,¬e⊆S)

theorem mem_blocked (A : Finset K) (T : Finset (Finset K)) (S : Finset K) :
    S∈blocked A T ↔ S⊆A ∧ ∀ e∈T,¬e⊆S := by
  classical
  simp [blocked]

theorem blocked_insert_bound {A e : Finset K} (T : Finset (Finset K)) :
    (blocked A (insert e T)).card ≤ (2^e.card-1)*(blocked (A\e) T).card := by
  classical
  let L := e.powerset.erase e
  let F (i : blocked A (insert e T)) : L × blocked (A\e) T :=
    ⟨⟨i.val∩e,by
      have bad := ((mem_blocked _ _ _).mp i.prop).2
      apply mem_erase.mpr
      refine ⟨?_,mem_powerset.mpr inter_subset_right⟩
      intro q
      apply bad e (mem_insert_self _ _)
      intro x hx
      exact (mem_inter.mp (q.symm ▸ hx)).1⟩,⟨i.val\e,by
      obtain ⟨SA,bad⟩ := (mem_blocked _ _ _).mp i.prop
      apply (mem_blocked _ _ _).mpr
      constructor
      · intro x hx
        have h := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨SA h.1,h.2⟩
      · intro x hx sub
        exact bad x (mem_insert_of_mem hx) (sub.trans sdiff_subset)⟩⟩
  have inject : Function.Injective F := by
    intro i j h
    apply Subtype.ext
    have same : i.val∩e=j.val∩e := congrArg (fun p : L × blocked (A\e) T=>p.1.val) h
    have diff : i.val\e=j.val\e := congrArg (fun p : L × blocked (A\e) T=>p.2.val) h
    ext x
    by_cases hc : x∈e
    · have h' := congrArg (x∈·) same
      exact eq_iff_iff.mp (by simpa only [mem_inter,hc,and_true] using h')
    · have h' := congrArg (x∈·) diff
      exact eq_iff_iff.mp (by simpa only [mem_sdiff,hc,not_false_eq_true,and_true] using h')
  have Lcard : L.card=2^e.card-1 := by
    dsimp [L]
    rw [card_erase_of_mem (mem_powerset.mpr Subset.rfl),card_powerset]
  have C := Fintype.card_le_of_injective F inject
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Lcard] at C
  exact C

theorem blocked_estimate (A : Finset K) (T : Finset (Finset K))
    (pack : Packed T) (small : ∀ e∈T,e⊆A ∧ e.card≤2) :
    4^T.card*(blocked A T).card≤2^A.card*3^T.card := by
  classical
  induction T using Finset.induction_on generalizing A with
  | empty => simp [blocked]
  | @insert e T fresh ih =>
    have eA := (small e (mem_insert_self _ _)).1
    have ec := (small e (mem_insert_self _ _)).2
    have sub (x : Finset K) (h : x∈T) : x⊆A\e ∧ x.card≤2 := by
      have ⟨s,c⟩ := small x (mem_insert_of_mem h)
      have d := Finset.disjoint_left.mp (pack _ (mem_insert_of_mem h) _ (mem_insert_self _ _)
        (fun eq=>fresh (eq ▸ h)))
      exact ⟨fun y hy=>mem_sdiff.mpr ⟨s hy,d hy⟩,c⟩
    have ex := ih (A\e) (fun x hx y hy d=>pack x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) d) sub
    have smallmul : 4*(2^e.card-1)≤3*2^e.card := by
      have vals : e.card=0 ∨ e.card=1 ∨ e.card=2 := by omega
      rcases vals with h|h|h <;> rw [h] <;> decide
    have localBound := blocked_insert_bound (A:=A) (e:=e) T
    have fac : 4*(blocked A (insert e T)).card ≤ 3*2^e.card*(blocked (A\e) T).card := calc
      _ ≤ 4*((2^e.card-1)*(blocked (A\e) T).card) := Nat.mul_le_mul_left _ localBound
      _ = (4*(2^e.card-1))*(blocked (A\e) T).card := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ smallmul
    have sizes : 2^e.card*2^(A\e).card=2^A.card := by
      rw [←pow_add,Nat.add_comm,card_sdiff_add_card_eq_card eA]
    rw [card_insert_of_notMem fresh,pow_succ,pow_succ]
    calc
      _ = 4^T.card*(4*(blocked A (insert e T)).card) := by ac_rfl
      _ ≤ 4^T.card*(3*2^e.card*(blocked (A\e) T).card) := Nat.mul_le_mul_left _ fac
      _ = (3*2^e.card)*(4^T.card*(blocked (A\e) T).card) := by ac_rfl
      _ ≤ (3*2^e.card)*(2^(A\e).card*3^T.card) := Nat.mul_le_mul_left _ ex
      _ = (2^e.card*2^(A\e).card)*(3^T.card*3) := by ac_rfl
      _ = _ := by rw [sizes]

section Finite
variable [Fintype K]

noncomputable def smallPalettes (m : ℕ) : Finset (Finset K) := by
  classical
  exact (univ : Finset K).powerset.filter (fun S=>S.card≤m)

theorem small_palette_mem (m : ℕ) (I : Finset K) :
    I∈smallPalettes m ↔ I.card≤m := by
  classical
  simp [smallPalettes]

theorem half_small (m : ℕ) (size : Fintype.card K=2*m+1) :
    2*(smallPalettes (K:=K) m).card=2^Fintype.card K := by
  classical
  let L := (univ : Finset K).powerset.filter (fun I=>¬I.card≤m)
  let Small := smallPalettes (K:=K) m
  have large_iff (I : Finset K) : I∈L ↔ m<I.card := by simp [L,not_le]
  let e : Small ≃ L :=
    { toFun := fun I=>⟨I.valᶜ,(large_iff _).mpr (by
        have h := (small_palette_mem m _).mp I.prop
        rw [card_compl,size]
        omega)⟩
      invFun := fun I=>⟨I.valᶜ,(small_palette_mem m _).mpr (by
        have h := (large_iff _).mp I.prop
        have s := card_le_univ I.val
        rw [card_compl,size]
        omega)⟩
      left_inv := fun _=>Subtype.ext (compl_compl _)
      right_inv := fun _=>Subtype.ext (compl_compl _) }
  have cardEq := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe] at cardEq
  have all := card_filter_add_card_filter_not (s:=(univ : Finset K).powerset) (fun S=>S.card≤m)
  change Small.card+L.card=(univ : Finset K).powerset.card at all
  rw [card_powerset,card_univ] at all
  change 2*Small.card=_
  omega

end Finite
end FewColors


/-! A positive exponential-order threshold for MathOverflow 199123. -/
namespace FewColors
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (col : V→V→K) (sym : ∀ a b,col a b=col b a)

noncomputable def failedPalettes (a b : V) : Finset (Finset K) := by
  classical
  exact (univ : Finset K).powerset.filter (fun S=>¬(paint col sym S).Reachable a b)

theorem failed_pair_bound {m : ℕ} (bad : ¬Good col sym m) (a b : V) :
    4^((m+1)/2)*(failedPalettes col sym a b).card≤2^Fintype.card K*3^((m+1)/2) := by
  classical
  by_cases same : a=b
  · subst b
    simp [failedPalettes,Reachable.rfl]
  obtain ⟨P,sub,pack,q⟩ := disjoint_pair_witnesses col sym bad (fun h=>same h)
  obtain ⟨T,ts,Tcount⟩ := exists_subset_card_eq q
  have packT : Packed T := fun x hx y hy d=>pack x (ts hx) y (ts hy) d
  have smallT (e : Finset K) (he : e∈T) : e⊆univ ∧ e.card≤2 :=
    ⟨subset_univ _,(pairSmall col a b (sub (ts he))).2⟩
  have inclusion : failedPalettes col sym a b⊆blocked (univ : Finset K) T := by
    intro I hI
    have H := (mem_filter.mp hI).2
    exact (mem_blocked _ _ _).mpr ⟨subset_univ _,fun e he sit=>
      H (pair_ensures_reach col sym a b I (sub (ts he)) sit)⟩
  have count := card_le_card inclusion
  have B := blocked_estimate (univ : Finset K) T packT smallT
  rw [card_univ,Tcount] at B
  exact (Nat.mul_le_mul_left _ count).trans B

/-- All colorings of K_n with 2m+1 colors admit a connected choice of at most
m colors once 2 n² 3^ceil(m/2) < 4^ceil(m/2). -/
theorem connected_palette_of_count {m : ℕ} (size : Fintype.card K=2*m+1)
    (numeric : 2*Fintype.card V^2*3^((m+1)/2)<4^((m+1)/2)) :
    Good col sym m := by
  classical
  by_contra bad
  let q := (m+1)/2
  let U : Finset (V×V) := univ
  let fails (p : V×V) := failedPalettes col sym p.1 p.2
  have localBound (p : V×V) : (fails p).card≤(2^Fintype.card K*3^q)/4^q := by
    have E := failed_pair_bound col sym bad p.1 p.2
    change 4^q*(fails p).card≤_ at E
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<(4:ℕ)))).mpr (by simpa [Nat.mul_comm] using E)
  have covers : smallPalettes (K:=K) m⊆U.biUnion fails := by
    intro I hI
    have sz := (small_palette_mem m I).mp hI
    have no : ¬(paint col sym I).Preconnected := fun connected=>bad ⟨I,sz,connected⟩
    change ¬∀ a b,(paint col sym I).Reachable a b at no
    push Not at no
    obtain ⟨a,b,ab⟩ := no
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ab⟩⟩
  have S := (card_le_card covers).trans (card_biUnion_le_card_mul U fails _ (fun p _=>localBound p))
  have Ucard : U.card=Fintype.card V^2 := by simp [U,Fintype.card_prod,pow_two]
  rw [Ucard] at S
  have half := half_small (K:=K) m size
  have divbound := Nat.div_mul_le_self (2^Fintype.card K*3^q) (4^q)
  have extra := Nat.mul_le_mul_right (4^q) (Nat.mul_le_mul_left 2 S)
  rw [←Nat.mul_assoc,half] at extra
  have rearrange : (2*Fintype.card V^2)*((2^Fintype.card K*3^q)/4^q)*4^q
      = (2*Fintype.card V^2)*(((2^Fintype.card K*3^q)/4^q)*4^q) := by ac_rfl
  rw [rearrange] at extra
  have H := extra.trans (Nat.mul_le_mul_left (2*Fintype.card V^2) divbound)
  have eq : (2*Fintype.card V^2)*(2^Fintype.card K*3^q)
      = 2^Fintype.card K*(2*Fintype.card V^2*3^q) := by ac_rfl
  rw [eq] at H
  exact (Nat.not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_left numeric (Nat.pow_pos (by decide : 0<(2:ℕ))))

private theorem exponent_gain (r : ℕ) (large : 3≤r) :
    2^(r/3)*3^r<4^r := by
  let a := r/3
  let b := r%3
  have rsplit : r=3*a+b := by dsimp [a,b]; omega
  have ap : 0<a := by dsimp [a]; omega
  have cmp : 54^a<64^a := Nat.pow_lt_pow_left (by decide) (by omega)
  have left : 2^a*3^r=54^a*3^b := by
    rw [rsplit,pow_add,pow_mul,←Nat.mul_assoc,←mul_pow]
    rfl
  have right : 4^r=64^a*4^b := by
    rw [rsplit,pow_add,pow_mul]
    rfl
  calc
    _ = 54^a*3^b := left
    _ < 64^a*3^b := Nat.mul_lt_mul_of_pos_right cmp (Nat.pow_pos (by decide : 0<(3:ℕ)))
    _ ≤ 64^a*4^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := right.symm

/-- One simple explicit exponential-order range; no attempts to optimize the
base or the small value of m are needed for the subexponential question. -/
theorem connected_palette_exponential {m : ℕ} (large : 24≤m)
    (size : Fintype.card K=2*m+1) (N : Fintype.card V≤2^(m/16)) :
    Good col sym m := by
  apply connected_palette_of_count col sym size
  let q := (m+1)/2
  have sq : Fintype.card V^2≤(2^(m/16))^2 := Nat.pow_le_pow_left N _
  have E : 1+2*(m/16)≤q/3 := by dsimp [q]; omega
  have step : 2*Fintype.card V^2≤2^(q/3) := by
    calc
      _ ≤ 2*(2^(m/16))^2 := Nat.mul_le_mul_left _ sq
      _ = 2^(1+2*(m/16)) := by rw [pow_add,Nat.mul_comm 2 (m/16),pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) E
  have big : 3≤q := by dsimp [q]; omega
  exact (Nat.mul_le_mul_right (3^q) step).trans_lt (exponent_gain q big)

/-- An all-natural formulation of the asymptotic question. With base 2 fixed,
the premise is precisely the usual `2^{o(m)}` order condition. -/
theorem subexponential_connected (n : ℕ→ℕ)
    (subexp : ∀ d : ℕ,0<d → ∃ M : ℕ,∀ m≥M,n m≤2^(m/d)) :
    ∃ M : ℕ,∀ m≥M,∀ (c : Fin (n m)→Fin (n m)→Fin (2*m+1))
      (s : ∀ a b,c a b=c b a),Good c s m := by
  obtain ⟨M,hM⟩ := subexp 16 (by decide)
  refine ⟨max M 24,?_⟩
  intro m hm c s
  exact connected_palette_exponential c s (by omega) (Fintype.card_fin _)
    (by rw [Fintype.card_fin]; exact hM m (by omega))

theorem pad_to_exact {m : ℕ} (size : m≤Fintype.card K) (h : Good col sym m) :
    ∃ I : Finset K,I.card=m ∧ (paint col sym I).Preconnected := by
  obtain ⟨S,ss,conn⟩ := h
  obtain ⟨T,ts,_,te⟩ := exists_subsuperset_card_eq (subset_univ S) ss (by simpa using size)
  have dominates : paint col sym S≤paint col sym T := fun _ _ e=>⟨e.1,ts e.2⟩
  exact ⟨T,te,fun a b=>(conn a b).mono dominates⟩

theorem exact_colour_count_answer (n : ℕ→ℕ)
    (subexp : ∀ d : ℕ,0<d → ∃ M : ℕ,∀ m≥M,n m≤2^(m/d)) :
    ∃ M : ℕ,∀ m≥M,∀ (c : Fin (n m)→Fin (n m)→Fin (2*m+1))
      (s : ∀ a b,c a b=c b a),
        ∃ I : Finset (Fin (2*m+1)),I.card=m ∧ (paint c s I).Preconnected := by
  obtain ⟨M,hM⟩ := subexponential_connected n subexp
  exact ⟨M,fun m hm c s=>pad_to_exact c s (by rw [Fintype.card_fin]; omega) (hM m hm c s)⟩

end FewColors

#print axioms FewColors.exact_colour_count_answer
#print axioms FewColors.connected_palette_of_count
#print axioms FewColors.connected_palette_exponential
