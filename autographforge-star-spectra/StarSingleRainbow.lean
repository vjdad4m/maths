import StarCographIso
import PathTwoRainbow

open Finset SimpleGraph StarCoordinates StarCographIso PathSingleRainbow

namespace StarSingleRainbow
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

private theorem leaf_must_color {m k : ℕ} (hk : 2≤k) {f : V m→Option (Fin k)}
    (h : Feasible (graph m) f) (v : Fin (m+1)) : f (some v)≠none := by
  intro z
  let i0 : Fin k := ⟨0,by omega⟩
  let i1 : Fin k := ⟨1,by omega⟩
  obtain ⟨a,va,fa⟩ := h (some v) z i0
  obtain ⟨b,vb,fb⟩ := h (some v) z i1
  have aa : a=none := by
    have q := (starGraph_adj.mp va).2
    simpa using q
  have bb : b=none := by
    have q := (starGraph_adj.mp vb).2
    simpa using q
  rw [aa] at fa
  rw [bb,fa] at fb
  have e := congrArg Fin.val (Option.some.inj fb)
  change 0=1 at e
  omega

private theorem weight_lower {m k : ℕ} (hk : 2≤k) {f : V m→Option (Fin k)}
    (h : Feasible (graph m) f) : m+1≤ColorWeight f := by
  classical
  let S := (univ : Finset (V m)).filter (fun v=>f v≠none)
  let e (v : Fin (m+1)) : S := ⟨some v,mem_filter.mpr ⟨mem_univ _,leaf_must_color hk h v⟩⟩
  have inj : Function.Injective e := fun a b eq=>Option.some.inj (congrArg Subtype.val eq)
  have cap := Fintype.card_le_of_injective e inj
  rw [Fintype.card_fin,Fintype.card_coe] at cap
  exact cap

def code (m k : ℕ) (hk : 2≤k) : V m→Option (Fin k)
  | none => none
  | some v => some (if h : v.val<k then ⟨v.val,h⟩ else ⟨0,by omega⟩)

private theorem code_ok {m k : ℕ} (hk : 2≤k) (q : k≤m+1) :
    Feasible (graph m) (code m k hk) := by
  intro v vc c
  cases v with
  | none =>
    let u : Fin (m+1) := ⟨c.val,c.isLt.trans_le q⟩
    refine ⟨some u,by simp [graph],?_⟩
    simp [code,u,c.isLt]
  | some v =>
    simp [code] at vc

private theorem code_weight (m k : ℕ) (hk : 2≤k) : ColorWeight (code m k hk)=m+1 := by
  have eq : (univ : Finset (V m)).filter (fun v=>code m k hk v≠none)=univ.erase none := by
    ext v
    rw [mem_filter,mem_erase]
    cases v <;> simp [code]
  rw [ColorWeight,eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_fin]
  omega

/-- On a star, all leaves must be colored when k≥2. If there are enough
leaves for all k colors, the center may stay uncolored. -/
theorem exact_star (m k : ℕ) (hk : 2≤k) :
    singleRainbowNumber (graph m) k=if k≤m+1 then m+1 else m+2 := by
  by_cases h : k≤m+1
  · rw [if_pos h]
    have e := code_weight m k hk
    have ok := code_ok hk h
    have wc : singleRainbowNumber (graph m) k≤m+1 := Nat.sInf_le ⟨code m k hk,ok,e⟩
    apply le_antisymm wc
    have ex : {w : ℕ | ∃ c : V m→Option (Fin k),Feasible (graph m) c ∧ ColorWeight c=w}.Nonempty :=
      ⟨_,code m k hk,ok,rfl⟩
    obtain ⟨f,hf,fc⟩ := Nat.sInf_mem ex
    change ColorWeight f=singleRainbowNumber (graph m) k at fc
    exact fc ▸ weight_lower hk hf
  · rw [if_neg h]
    have cap : ∀ v,(graph m).degree v<k := by
      intro v
      have d := (graph m).degree_lt_card_verts v
      rw [Fintype.card_option,Fintype.card_fin] at d
      omega
    rw [below_degree _ (by omega : 0<k) cap,Fintype.card_option,Fintype.card_fin]

theorem exact_cograph_tree {U : Type*} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    (hn : 2≤Fintype.card U) (tr : G.IsTree) (p4 : P4Free G)
    (k : ℕ) (hk : 2≤k) :
    singleRainbowNumber G k=if k<Fintype.card U then Fintype.card U-1 else Fintype.card U := by
  obtain ⟨m,sz,⟨F⟩⟩ := nontrivial_cograph_tree_iso hn tr p4
  rw [←PathTwoRainbow.rainbow_iso F k,exact_star m k hk,sz]
  split <;> split <;> omega

#print axioms exact_star
#print axioms exact_cograph_tree
end StarSingleRainbow
