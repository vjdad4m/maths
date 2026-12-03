import DagColoredDegree

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagDegreeSignatures
open DagColoredDegree

namespace DagColoredDegree
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {C V W : Type} [Fintype C] [DecidableEq C] [DecidableEq V] [DecidableEq W]

def histogram (E : V→V→Option C) (S : Finset V) (x : C→ℕ) : ℕ :=
  (S.filter (fun v=>vec E S v=x)).card

theorem vec_iso {E : V→V→Option C} {F : W→W→Option C} {S : Finset V} {T : Finset W}
    (e : S≃T) (h : ∀ a b : S,E a b=F (e a) (e b)) (v : S) :
    vec E S v=vec F T (e v) := by
  funext c
  have eq : fiber E S v (some c)=S.filter (fun (w : V)=>(w : V)≠(v : V) ∧ E v w=some c) := by
    ext w
    simp only [fiber,mem_filter,mem_erase]
    tauto
  have eq' : fiber F T (e v) (some c)=T.filter (fun (w : W)=>(w : W)≠(e v : W) ∧ F (e v) w=some c) := by
    ext w
    simp only [fiber,mem_filter,mem_erase]
    tauto
  rw [vec,vec,eq,eq']
  apply card_filter_iso e
  intro w
  have ne : (w : V)≠v ↔ (e w : W)≠e v := by
    rw [ne_eq,ne_eq,Subtype.coe_inj,Subtype.coe_inj,e.injective.eq_iff]
  rw [ne,h v w]

theorem histogram_iso {E : V→V→Option C} {F : W→W→Option C}
    {S : Finset V} {T : Finset W} (e : S≃T) (h : ∀ a b : S,E a b=F (e a) (e b)) (x : C→ℕ) :
    histogram E S x=histogram F T x := by
  apply card_filter_iso e
  intro v
  rw [vec_iso e h v]

theorem mass_up (x : C→ℕ) (c : C) : mass (up x c)=mass x+1 := by
  unfold mass
  rw [←sum_erase_add univ (up x c) (mem_univ c),←sum_erase_add univ x (mem_univ c)]
  have eq : (∑ i∈univ.erase c,up x c i)=∑ i∈univ.erase c,x i := by
    apply sum_congr rfl
    intro i hi
    simp [up,(mem_erase.mp hi).1]
  rw [eq]
  simp [up,Nat.add_assoc]

private theorem down_eq_iff_up (x t : C→ℕ) (c : C) (pos : 0<x c) :
    down x c=t ↔ x=up t c := by
  constructor
  · intro d
    funext i
    have p := congrFun d i
    by_cases eq : i=c
    · subst i
      simp [down] at p
      simp [up]
      omega
    · simpa [down,up,eq] using p
  · intro u
    funext i
    have p := congrFun u i
    by_cases eq : i=c
    · subst i
      simp [up] at p
      simp [down,p]
    · simpa [down,up,eq] using p

private theorem indicator_decr (x t : C→ℕ) (c : C) :
    x c • (if down x c=t then (1:ℕ) else 0)=
      (t c+1)*(if x=up t c then 1 else 0) := by
  by_cases pos : 0<x c
  · simp only [down_eq_iff_up _ _ _ pos]
    by_cases b : x=up t c <;> simp [b,up,Nat.nsmul_eq_mul]
  · have z : x c=0 := by omega
    have b : x≠up t c := by
      intro eq
      have h := congrFun eq c
      simp [up,z] at h
    simp [z,b]

theorem recurrence (E : Fin (n+1)→Fin (n+1)→Option C) (x : C→ℕ) :
    (∑ p : Fin (n+1),histogram E (univ.erase p) x)=
    (n-mass x)*histogram E univ x +
      ∑ c, (x c+1)*histogram E univ (up x c) := by
  classical
  have as_sum (S : Finset (Fin (n+1))) (y : C→ℕ) :
      histogram E S y=∑ v∈S,if vec E S v=y then (1:ℕ) else 0 :=
    (sum_boole (fun v=>vec E S v=y) S).symm
  let I (y : C→ℕ) : ℕ := if y=x then 1 else 0
  have first (y : C→ℕ) : (n-mass y) • I y=(n-mass x)*I y := by
    by_cases eq : y=x <;> simp [I,eq,Nat.nsmul_eq_mul]
  simp_rw [as_sum (univ.erase _) x]
  change (∑ p : Fin (n+1),∑ v∈univ.erase p,I (vec E (univ.erase p) v))=_
  rw [deletion_transform E I]
  simp_rw [first]
  unfold I
  simp_rw [indicator_decr]
  rw [sum_add_distrib,←mul_sum,←as_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro c _
  rw [←mul_sum,←as_sum]

def SameColoredDeck (E F : Fin (n+1)→Fin (n+1)→Option C) : Prop :=
  ∃ π : Equiv.Perm (Fin (n+1)),∀ p,∃ e : (univ.erase p : Finset _)≃(univ.erase (π p) : Finset _),
    ∀ a b : (univ.erase p : Finset _),E a b=F (e a) (e b)

theorem sum_from_deck {E F : Fin (n+1)→Fin (n+1)→Option C}
    (d : SameColoredDeck E F) (x : C→ℕ) :
    (∑ p : Fin (n+1),histogram E (univ.erase p) x)=
      ∑ p : Fin (n+1),histogram F (univ.erase p) x := by
  obtain ⟨π,mp⟩ := d
  calc
    _ = ∑ p : Fin (n+1),histogram F (univ.erase (π p)) x := by
      apply sum_congr rfl
      intro p _
      obtain ⟨e,h⟩ := mp p
      exact histogram_iso e h x
    _ = _ := Equiv.sum_comp π (fun p=>histogram F (univ.erase p) x)

private theorem exceeds_support {E : Fin (n+1)→Fin (n+1)→Option C}
    (sparse : ∀ v,mass (vec E univ v)<n) {x : C→ℕ} (xhi : n≤mass x) :
    histogram E univ x=0 := by
  unfold histogram
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have z := sparse v
  rw [(mem_filter.mp hv).2] at z
  omega

/-- When every vertex has a non-neighbor, the full histogram of colored degrees
is determined by the vertex-deletion deck, for any finite alphabet of colors. -/
theorem histogram_recover {E F : Fin (n+1)→Fin (n+1)→Option C}
    (d : SameColoredDeck E F) (eS : ∀ v,mass (vec E univ v)<n)
    (fS : ∀ v,mass (vec F univ v)<n) (x : C→ℕ) :
    histogram E univ x=histogram F univ x := by
  have descend (k : ℕ) (x : C→ℕ) (hk : n-mass x=k) :
      histogram E univ x=histogram F univ x := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases xp : mass x<n
      · have eq := sum_from_deck d x
        rw [recurrence,recurrence] at eq
        have tails :
            (∑ c,(x c+1)*histogram E univ (up x c))=
              ∑ c,(x c+1)*histogram F univ (up x c) := by
          apply sum_congr rfl
          intro c _
          rw [ih (n-mass (up x c)) (by rw [mass_up]; omega) (up x c) rfl]
        rw [tails,Nat.add_right_cancel_iff] at eq
        exact Nat.eq_of_mul_eq_mul_left (by omega) eq
      · rw [exceeds_support eS (by omega),exceeds_support fS (by omega)]
  exact descend _ x rfl

#print axioms histogram_recover
end DagColoredDegree
