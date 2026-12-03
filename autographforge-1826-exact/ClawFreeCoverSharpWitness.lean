import ClawFreeDegreeCoverExamples
import ClawFreeCoverSharpBound

namespace ClawFreeCoverSharpWitness
open Finset SimpleGraph ClawFreeRemovableEdge ClawFreeEdgeCover ClawFreeDegreeCoverBound
open ClawFreeDegreeCoverExamples
open scoped BigOperators Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false

abbrev V := Fin 36
def comp (v : V) : Fin 10 :=
  if v.val<15 then ⟨v.val/5,by omega⟩ else ⟨3+(v.val-15)/3,by have := v.isLt; omega⟩

def loc (v : V) : ℕ := if v.val<15 then v.val%5 else (v.val-15)%3

private theorem same_loc (a b : V) (c : comp a=comp b) (v : loc a=loc b) : a=b := by
  apply Fin.ext
  have e := congrArg Fin.val c
  by_cases ra : a.val<15 <;> by_cases rb : b.val<15 <;> simp [comp,loc,ra,rb] at e v <;> omega

def G : SimpleGraph V where
  Adj a b := comp a=comp b ∧ (if (comp a).val<3 then cap (loc a) (loc b) else a≠b)
  symm := ⟨fun a b e=>⟨e.1.symm,by
    rw [←e.1]
    by_cases c : (comp a).val<3
    · have h : cap (loc a) (loc b) := by simpa [c] using e.2
      rw [if_pos c]
      exact cap_symm.symm _ _ h
    · simpa [c,ne_comm] using e.2⟩⟩
  loopless := ⟨fun v e=>by
    have h := e.2
    by_cases q : (comp v).val<3 <;> simp [q,cap] at h⟩

instance : DecidableRel G.Adj := fun a b=>
  inferInstanceAs (Decidable (comp a=comp b ∧ (if (comp a).val<3 then cap (loc a) (loc b) else a≠b)))

private theorem cap_kernel : ∀ v a b c : Fin 5,cap v.val a.val→cap v.val b.val→cap v.val c.val→
    a≠b→a≠c→b≠c→¬cap a.val b.val→¬cap a.val c.val→¬cap b.val c.val→False := by decide +kernel

private theorem loc_le (v : V) : loc v<5 := by unfold loc; split <;> omega

theorem clawfree : ClawFree G := by
  intro v a b c va vb vc ab ac bc nab nac nbc
  have va' := va.1
  have vb' := vb.1
  have vc' := vc.1
  by_cases h : (comp v).val<3
  · let w (x : V) : Fin 5 := ⟨loc x,loc_le _⟩
    have hne (x y : V) (cp : comp x=comp y) (e : x≠y) : w x≠w y :=
      fun hh=>e (same_loc x y cp (congrArg Fin.val hh))
    have N (x y : V) (cx : comp v=comp x) (cy : comp v=comp y) (no : ¬G.Adj x y) :
        ¬cap (loc x) (loc y) := by
      intro k
      refine no ⟨cx.symm.trans cy,?_⟩
      rw [←cx,if_pos h]
      exact k
    apply cap_kernel (w v) (w a) (w b) (w c)
      (by simpa [w,h] using va.2) (by simpa [w,h] using vb.2) (by simpa [w,h] using vc.2)
      (hne a b (va'.symm.trans vb') ab) (hne a c (va'.symm.trans vc') ac)
      (hne b c (vb'.symm.trans vc') bc)
      (N a b va' vb' nab) (N a c va' vc' nac) (N b c vb' vc' nbc)
  · refine nab ⟨va'.symm.trans vb',?_⟩
    rw [←va',if_neg h]
    exact ab

theorem degrees : ∀ v : V,0<G.degree v ∧ G.degree v≤3 := by decide +kernel

private def coverWitness : Finset (Sym2 V) :=
  {s(0,2),s(1,3),s(0,4),s(5,7),s(6,8),s(5,9),s(10,12),s(11,13),s(10,14),
    s(15,16),s(16,17),s(18,19),s(19,20),s(21,22),s(22,23),s(24,25),s(25,26),
    s(27,28),s(28,29),s(30,31),s(31,32),s(33,34),s(34,35)}

theorem cover_exact : edgeCover G=23 := by
  have e : 23∈CoverSizes G :=
    ⟨coverWitness,by decide +kernel,by unfold Covered; decide +kernel,by decide +kernel⟩
  apply le_antisymm (Nat.sInf_le e)
  obtain ⟨E,inG,cov,card⟩ := Nat.sInf_mem (show (CoverSizes G).Nonempty from ⟨23,e⟩)
  change E.card=edgeCover G at card
  have b := BlockCoverLower.size_bound (G:=G) comp (fun _ _ e=>e.1) E inG cov
  have r : (∑ i : Fin 10,((BlockCoverLower.block comp i).card+1)/2)=23 := by decide +kernel
  rwa [r,card] at b

theorem subtotal_exact : subtotal G=12 := by
  have good : 12∈SubtotalSizes G :=
    ⟨{0,1,2,3,5,6,7,8,10,11,12,13},by decide +kernel,by decide +kernel⟩
  have q := three_subtotal G ⟨12,good⟩ (fun v=>(degrees v).2)
  rw [Fintype.card_fin] at q
  exact le_antisymm (Nat.sInf_le good) (by omega)

theorem sharp : ClawFree G ∧ (∀ v : V,0<G.degree v ∧ G.degree v≤3) ∧
    12*edgeCover G=23*subtotal G := by
  refine ⟨clawfree,degrees,?_⟩
  rw [cover_exact,subtotal_exact]

#print axioms sharp
end ClawFreeCoverSharpWitness
