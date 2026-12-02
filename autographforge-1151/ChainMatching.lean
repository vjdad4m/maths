import ChainGraph
import PlanarSaturationChain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace ChainMatching
open Finset SimpleGraph PlanarSaturation PlanarSaturationChain ChainGraph

abbrev Eds (t : ℕ) := Finset (Finset (Vert t))

noncomputable def edgeFamily (t : ℕ) : Eds t :=
  (chain t).edgeFinset.image Sym2.toFinset

theorem edge_iff {t : ℕ} (e : Finset (Vert t)) :
    e∈edgeFamily t ↔ ∃ x y, (chain t).Adj x y ∧ e={x,y} := by
  constructor
  · intro hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,(chain t).mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,e,rfl⟩
    exact mem_image.mpr ⟨s(x,y),(chain t).mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

def MatchingOf {t : ℕ} (M : Eds t) : Prop :=
  ∀ a∈M, ∀ b∈M, a≠b → Disjoint a b

def IsMax {t : ℕ} (M : Eds t) : Prop :=
  M⊆edgeFamily t ∧ MatchingOf M ∧ ∀ e∈edgeFamily t, ∃ d∈M, ¬Disjoint d e

def lift {t : ℕ} (i : Fin t) (e : E) : Finset (Vert t) :=
  (ends e).image (Prod.mk i)

private theorem mem_lift {t : ℕ} (i : Fin t) (e : E) (x : Vert t) :
    x∈lift i e ↔ x.1=i ∧ x.2∈ends e := by
  rcases x with ⟨j,v⟩
  simp [lift,and_comm,eq_comm]

private theorem lift_pair {t : ℕ} (i : Fin t) (e : E) (u v : V)
    (h : ends e={u,v}) : lift i e = {(i,u),(i,v)} := by
  simp [lift,h]

private theorem lift_inj {t : ℕ} (i : Fin t) : Function.Injective (lift i) := by
  intro e f h
  apply ends_injective
  ext v
  have he := mem_lift i e (i,v)
  have hf := mem_lift i f (i,v)
  rw [h] at he
  simpa using he.symm.trans hf

private theorem core_mem (e : E) : e∈core ↔ e≠13 ∧ e≠18 := by
  simp [core,indices,List.mem_finRange]

private theorem lift_edge {t : ℕ} (i : Fin t) {e : E} (he : e∈core) :
    lift i e∈edgeFamily t := by
  have h := (core_mem e).mp he
  have ee : ends e={(endsPair e).1,(endsPair e).2} := rfl
  refine (edge_iff _).mpr ⟨(i,(endsPair e).1),(i,(endsPair e).2),?_,lift_pair i e _ _ ee⟩
  exact Or.inl ⟨rfl,e,h.1,h.2,ee⟩

noncomputable def inside {t : ℕ} (M : Eds t) (i : Fin t) : Finset E :=
  core.toFinset.filter fun e => lift i e∈M

private theorem inside_mem {t : ℕ} (M : Eds t) (i : Fin t) (e : E) :
    e∈inside M i ↔ e∈core ∧ lift i e∈M := by simp [inside]

def Ext {t : ℕ} (M : Eds t) (i : Fin t) (v : V) : Prop :=
  ∃ y, patch (i,v)=some y ∧ ({(i,v),y}:Finset (Vert t))∈M

private theorem ext_port {t : ℕ} {M : Eds t} {i : Fin t} {v : V}
    (h : Ext M i v) : port v := by
  obtain ⟨y,h,_⟩ := h
  exact patch_port (i,v) y h

private def encode (a b c d : Bool) : Fin 16 :=
  ⟨(if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+(if d then 8 else 0),by
    split <;> split <;> split <;> split <;> omega⟩

private theorem encode_bits (a b c d : Bool) (v : V) :
    portMask (encode a b c d) v =
    ((((v==9)&&a)||((v==14)&&b)) || (((v==5)&&c)||((v==8)&&d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

noncomputable def code {t : ℕ} (M : Eds t) (i : Fin t) : Fin 16 := by
  classical
  exact encode (decide (Ext M i 9)) (decide (Ext M i 14)) (decide (Ext M i 5)) (decide (Ext M i 8))

theorem code_correct {t : ℕ} (M : Eds t) (i : Fin t) (v : V) :
    portMask (code M i) v=true ↔ Ext M i v := by
  classical
  by_cases h : port v
  · change v=9 ∨ v=14 ∨ v=5 ∨ v=8 at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [code,encode_bits]
  · have no : ¬Ext M i v := fun q => h (ext_port q)
    unfold port at h
    push Not at h
    simp [code,encode_bits,no,h.1,h.2.1,h.2.2.1,h.2.2.2]

private theorem mem_occupied {t : ℕ} (M : Eds t) (i : Fin t) (v : V) :
    v∈occupied (portMask (code M i)) ↔ Ext M i v := by
  simpa [occupied] using code_correct M i v

theorem ext_compat {t : ℕ} (M : Eds t) (i : Fin t) (h : i.val+1 < t) :
    portMask (code M i) 5=portMask (code M ⟨i.val+1,h⟩) 9 := by
  let j : Fin t := ⟨i.val+1,h⟩
  have hpatch : patch (i,(5:V))=some (j,9) := join_first i h
  have hinv := patch_reverse (i,5) (j,9) hpatch
  have eq : Ext M i 5 ↔ Ext M j 9 := by
    constructor
    · rintro ⟨y,hy,mem⟩
      rw [hpatch,Option.some.injEq] at hy
      subst y
      exact ⟨(i,5),hinv,by simpa [pair_comm] using mem⟩
    · rintro ⟨y,hy,mem⟩
      rw [hinv,Option.some.injEq] at hy
      subst y
      exact ⟨(j,9),hpatch,by simpa [pair_comm] using mem⟩
  have ee := (code_correct M i 5).trans (eq.trans (code_correct M j 9).symm)
  change portMask (code M i) 5 = portMask (code M j) 9
  cases h₁ : portMask (code M i) 5 <;> cases h₂ : portMask (code M j) 9 <;> simp_all

private theorem match_inside {t : ℕ} (M : Eds t) (hm : MatchingOf M) (i : Fin t) :
    PlanarSaturation.Matching (inside M i) := by
  intro e he f hf ne
  have h₁ := (inside_mem M i e).mp he
  have h₂ := (inside_mem M i f).mp hf
  have hd := hm _ h₁.2 _ h₂.2 (fun h => ne (lift_inj i h))
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact Finset.disjoint_left.mp hd ((mem_lift i e (i,v)).mpr ⟨rfl,hv⟩)
    ((mem_lift i f (i,v)).mpr ⟨rfl,hw⟩)

private theorem no_conflict_with_patch {t : ℕ} (i : Fin t) {e : E} (he : e∈core)
    (v : V) (w : Vert t) (hp : patch (i,v)=some w) :
    lift i e ≠ ({(i,v),w}:Finset (Vert t)) := by
  intro h
  have mh : w∈lift i e := h.symm ▸ (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hw,hwe⟩ := (mem_lift i e w).mp mh
  have hv : v∈ends e := ((mem_lift i e (i,v)).mp (h.symm ▸ mem_insert_self ..)).2
  have he' : ends e={v,w.2} := by
    have hh : (ends e).card=2 := by simp [ends,distinct_ends]
    have ne : v≠w.2 := patch_different _ _ hp
    have sub : ({v,w.2}:Finset V)⊆ends e := insert_subset hv (singleton_subset_iff.mpr hwe)
    exact (eq_of_subset_of_card_le sub (by simp [hh,ne])).symm
  have hcore := (core_mem e).mp he
  exact patch_separate (i,v) w hp ⟨hw.symm,⟨e,hcore.1,hcore.2,he'⟩⟩

private theorem inside_free {t : ℕ} (M : Eds t) (hm : MatchingOf M) (i : Fin t) :
    ∀ e∈inside M i, Disjoint (occupied (portMask (code M i))) (ends e) := by
  intro e he
  obtain ⟨hce,hme⟩ := (inside_mem M i e).mp he
  apply Finset.disjoint_left.mpr
  intro v hmPort hv
  obtain ⟨w,hp,hmp⟩ := (mem_occupied M i v).mp hmPort
  have ne := no_conflict_with_patch i hce v w hp
  have hd := hm _ hme _ hmp ne
  exact Finset.disjoint_left.mp hd ((mem_lift i e (i,v)).mpr ⟨rfl,hv⟩)
    (mem_insert_self ..)

/-- A graph edge through a vertex either is lifted from that vertex's core
block, or is the unique patch edge incident to its port. -/
private theorem classify_cover {t : ℕ} (M : Eds t) (hm : M⊆edgeFamily t)
    (i : Fin t) (v : V) (e : Finset (Vert t)) (he : e∈M) (hv : (i,v)∈e) :
    Ext M i v ∨ ∃ a∈inside M i, v∈ends a := by
  obtain ⟨x,y,ex,heq⟩ := (edge_iff e).mp (hm he)
  rw [heq] at hv
  simp only [mem_insert,mem_singleton] at hv
  have ordered : ∃ w, (chain t).Adj (i,v) w ∧ e={(i,v),w} := by
    rcases hv with a|a
    · exact ⟨y,a.symm ▸ ex,by rw [heq,a]⟩
    · exact ⟨x,a.symm ▸ ex.symm,by rw [heq,a,pair_comm]⟩
  obtain ⟨w,had,eq⟩ := ordered
  rcases had with ⟨hBlock,hCore⟩|hPatch
  · obtain ⟨a,ha,hb,hc⟩ := hCore
    have names : w=(i,w.2) := Prod.ext hBlock.symm rfl
    have el : lift i a=e := by rw [lift_pair i a _ _ hc,eq]; conv_rhs => rw [names]
    have haCore := (core_mem a).mpr ⟨ha,hb⟩
    exact Or.inr ⟨a,(inside_mem M i a).mpr ⟨haCore,el.symm ▸ he⟩,
      hc.symm ▸ mem_insert_self ..⟩
  · exact Or.inl ⟨w,hPatch,eq ▸ he⟩

private theorem core_hit {t : ℕ} (M : Eds t) (hm : IsMax M) (i : Fin t) :
    ∀ e∈core, ¬Disjoint (occupied (portMask (code M i))) (ends e) ∨
      ∃ a∈inside M i, ¬Disjoint (ends a) (ends e) := by
  intro e he
  obtain ⟨f,hf,hd⟩ := hm.2.2 _ (lift_edge i he)
  obtain ⟨x,hxf,hxe⟩ := not_disjoint_iff.mp hd
  obtain ⟨h₁,h₂⟩ := (mem_lift i e x).mp hxe
  have hEq : x=(i,x.2) := Prod.ext h₁ rfl
  have q := classify_cover M hm.1 i x.2 f hf (hEq ▸ hxf)
  rcases q with ext|⟨a,ha,ma⟩
  · exact Or.inl (not_disjoint_iff.mpr ⟨x.2,(mem_occupied M i x.2).mpr ext,h₂⟩)
  · exact Or.inr ⟨a,ha,not_disjoint_iff.mpr ⟨x.2,ma,h₂⟩⟩

#print axioms core_hit
#print axioms ext_compat

def touched {t : ℕ} (M : Eds t) : Finset (Vert t) := M.biUnion id
def onBlock {t : ℕ} (M : Eds t) (i : Fin t) : Finset V :=
  univ.filter fun v => (i,v)∈touched M

private theorem onBlock_eq {t : ℕ} (M : Eds t) (hm : IsMax M) (i : Fin t) :
    onBlock M i=occupied (portMask (code M i)) ∪ (inside M i).biUnion ends := by
  ext v
  constructor
  · intro h
    have hh : (i,v)∈touched M := (mem_filter.mp h).2
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hh
    rcases classify_cover M hm.1 i v e he hv with form|⟨a,ma,va⟩
    · exact mem_union.mpr (Or.inl ((mem_occupied M i v).mpr form))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨a,ma,va⟩))
  · intro h
    have hh : (i,v)∈touched M := by
      rcases mem_union.mp h with hExt|hInt
      · obtain ⟨w,_,hw⟩ := (mem_occupied M i v).mp hExt
        exact mem_biUnion.mpr ⟨_,hw,mem_insert_self ..⟩
      · obtain ⟨e,he,hv⟩ := mem_biUnion.mp hInt
        exact mem_biUnion.mpr ⟨lift i e,((inside_mem M i e).mp he).2,
          (mem_lift i e (i,v)).mpr ⟨rfl,hv⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hh⟩

private theorem end_count (e : E) : (ends e).card=2 := by simp [ends,distinct_ends]

theorem local_weight_eq {t : ℕ} (M : Eds t) (hm : IsMax M) (i : Fin t) :
    (onBlock M i).card=2*(inside M i).card+externalCount (code M i) := by
  classical
  have hd : Disjoint (occupied (portMask (code M i))) ((inside M i).biUnion ends) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    obtain ⟨e,he,me⟩ := mem_biUnion.mp h
    exact Finset.disjoint_left.mp (inside_free M hm.2.1 i e he) hv me
  have hc : ((inside M i).biUnion ends).card=2*(inside M i).card := by
    have hh : (↑(inside M i) : Set E).PairwiseDisjoint ends :=
      fun _ hu _ hv hn => match_inside M hm.2.1 i _ hu _ hv hn
    rw [card_biUnion hh]
    simp [end_count,Nat.mul_comm]
  change _ = _ + (occupied (portMask (code M i))).card
  rw [onBlock_eq M hm i,card_union_of_disjoint hd,hc,Nat.add_comm]

theorem onBlock_two {t : ℕ} (M : Eds t) (hm : IsMax M) (i : Fin t)
    (hi : i.val+1 < t) :
    25≤(onBlock M i).card+(onBlock M ⟨i.val+1,hi⟩).card := by
  let j : Fin t := ⟨i.val+1,hi⟩
  have hh := consecutive_occupations (code M i) (code M j) (inside M i) (inside M j)
    (match_inside M hm.2.1 i) (match_inside M hm.2.1 j)
    (fun e he => ((inside_mem M i e).mp he).1)
    (fun e he => ((inside_mem M j e).mp he).1)
    (inside_free M hm.2.1 i) (inside_free M hm.2.1 j)
    (core_hit M hm i) (core_hit M hm j) (ext_compat M i hi)
  rwa [← local_weight_eq M hm i,← local_weight_eq M hm j] at hh

private theorem touched_count {t : ℕ} (M : Eds t) (hm : IsMax M) :
    (touched M).card = 2*M.card := by
  classical
  have hh : (↑M : Set (Finset (Vert t))).PairwiseDisjoint id := by
    intro a ha b hb ne
    exact hm.2.1 a ha b hb ne
  rw [touched,card_biUnion hh]
  calc (∑ e∈M,(id e).card) = ∑ _e∈M,2 := by
        apply sum_congr rfl
        intro e he
        obtain ⟨u,v,ad,rfl⟩ := (edge_iff e).mp (hm.1 he)
        simp [ad.ne]
      _ = 2*M.card := by simp [Nat.mul_comm]

private theorem touched_sum {t : ℕ} (M : Eds t) :
    (touched M).card = ∑ i : Fin t,(onBlock M i).card := by
  classical
  have hh := card_eq_sum_card_fiberwise (s:=touched M) (t:=(univ : Finset (Fin t)))
    (f:=Prod.fst) (fun _ _ => mem_univ _)
  rw [hh]
  apply sum_congr rfl
  intro i _
  have eq : ((touched M).filter fun z => z.1=i) = (onBlock M i).image (Prod.mk i) := by
    ext z
    rcases z with ⟨j,v⟩
    simp [onBlock,and_comm]
    grind
  rw [eq,card_image_of_injective _ fun _ _ e => congrArg Prod.snd e]

private def pairIdx {k : ℕ} (j : Fin k × Bool) : Fin (2*k) :=
  ⟨2*j.1.val+(if j.2 then 1 else 0),by have := j.1.isLt; split <;> omega⟩

private theorem pairBijective (k : ℕ) : Function.Bijective (@pairIdx k) := by
  constructor
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have h := congrArg Fin.val eq
    change 2*i.val+(if b then 1 else 0)=2*j.val+(if c then 1 else 0) at h
    cases b <;> cases c <;> simp at h <;> try omega
    all_goals exact Prod.ext (Fin.ext (by omega)) rfl
  · intro i
    let j : Fin k := ⟨i.val/2,by have := i.isLt; omega⟩
    refine ⟨(j,decide (i.val%2=1)), Fin.ext ?_⟩
    change 2*(i.val/2)+(if decide (i.val%2=1) then 1 else 0)=i.val
    by_cases h : i.val%2=1 <;> simp [h] <;> omega

/-- Each pair of consecutive 18-vertex blocks contributes at least 25 matched
vertices, even allowing matching edges crossing either exterior interface. -/
theorem matching_bound (k : ℕ) (M : Eds (2*k)) (hm : IsMax M) :
    25*k≤2*M.card := by
  classical
  let e : (Fin k × Bool) ≃ Fin (2*k) := Equiv.ofBijective pairIdx (pairBijective k)
  have ss : (∑ j : Fin k × Bool,(onBlock M (pairIdx j)).card) =
      ∑ i : Fin (2*k),(onBlock M i).card :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [Fintype.sum_prod_type] at ss
  have h : 25*k≤∑ j : Fin k, ∑ b : Bool, (onBlock M (pairIdx (j,b))).card := by
    calc 25*k = ∑ _j : Fin k,25 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun j _ => by
        let i : Fin (2*k) := pairIdx (j,false)
        have hi : i.val+1 < 2*k := by change 2*j.val+1 < 2*k; have := j.isLt; omega
        have hI : (⟨i.val+1,hi⟩:Fin (2*k))=pairIdx (j,true) := by
          apply Fin.ext
          rfl
        have hL := onBlock_two M hm i hi
        rw [hI] at hL
        simpa [Fintype.sum_bool,Nat.add_comm,i] using hL
  rw [ss,← touched_sum M,touched_count M hm] at h
  exact h

#print axioms local_weight_eq
#print axioms matching_bound

private theorem exists_maximal (t : ℕ) : ∃ M : Eds t, IsMax M := by
  classical
  let L := (edgeFamily t).powerset.filter MatchingOf
  have he : (∅ : Eds t)∈L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [MatchingOf]⟩
  obtain ⟨M,hm,hmax⟩ := exists_max_image L Finset.card ⟨∅,he⟩
  obtain ⟨hsub,hmatch⟩ := mem_filter.mp hm
  have hsub := mem_powerset.mp hsub
  refine ⟨M,hsub,hmatch,?_⟩
  intro e he
  by_contra hn
  push Not at hn
  have e_not : e∉M := by
    intro hm
    obtain ⟨u,v,ad,rfl⟩ := (edge_iff e).mp he
    have e_mem : u∈({u,v}:Finset (Vert t)) := mem_insert_self ..
    exact Finset.disjoint_left.mp (hn _ hm) e_mem e_mem
  have hnew : insert e M∈L := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset he hsub),?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hb with q|q
    · exact (ne (h.trans q.symm)).elim
    · subst a
      exact (hn b q).symm
    · subst b
      exact hn a h
    · exact hmatch a h b q ne
  have h := hmax (insert e M) hnew
  rw [card_insert_of_notMem e_not] at h
  omega

noncomputable def saturationNumber (t : ℕ) :=
  sInf {n : ℕ | ∃ M : Eds t, IsMax M ∧ M.card=n}

theorem saturation_bound (k : ℕ) : 25*k≤2*saturationNumber (2*k) := by
  let L := {n : ℕ | ∃ M : Eds (2*k), IsMax M ∧ M.card=n}
  obtain ⟨M,hm⟩ := exists_maximal (2*k)
  have he : M.card∈L := ⟨M,hm,rfl⟩
  obtain ⟨R,hr,heq⟩ := Nat.sInf_mem (s:=L) ⟨_,he⟩
  change R.card=saturationNumber (2*k) at heq
  rw [← heq]
  exact matching_bound k R hr

/-- This mathematical gap is unbounded on the explicit connected cubic
chains. Planarity of the actual embedding is established separately. -/
theorem connected_gap (a : ℕ) : ∃ t, 0 < t ∧ (chain t).Connected ∧
    (∀ v, (chain t).degree v=3) ∧ totalNumber t + a < saturationNumber t := by
  let k := 2*a+2
  have hk : 0 < 2*k := by dsimp [k]; omega
  refine ⟨2*k,hk,ChainGraph.connected _ hk,ChainGraph.cubic _,?_⟩
  have h := saturation_bound k
  rw [exact_total]
  dsimp [k] at *
  omega

#print axioms saturation_bound
#print axioms connected_gap
end ChainMatching
