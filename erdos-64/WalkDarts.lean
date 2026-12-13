import WalkCollisions
import WalkSurvival
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Nonbacktracking walk on darts
We label each state by its tail. No regularity is needed.
-/

namespace Erdos64.Walks
open Finset Matrix SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def weight (x : V) : ℝ := ((G.degree x - 1 : ℕ) : ℝ)⁻¹

def block : Kernel G.Dart := Matrix.of fun a b =>
  if b ≠ a ∧ b.fst = a.fst then weight G a.fst else 0

def transition : Kernel G.Dart := Matrix.of fun a b => block G a.symm b

def same : Kernel G.Dart := Matrix.of fun a b =>
  if b.fst = a.fst then (G.degree a.fst : ℝ)⁻¹ else 0

def rev (H : SimpleGraph V) : H.Dart ≃ H.Dart :=
  ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩

theorem block_symm (a b : G.Dart) : block G a b = block G b a := by
  by_cases he : b.fst = a.fst
  · simp [block,he,ne_comm]
  · simp [block,he,Ne.symm he]

omit [DecidableEq V] in
theorem weight_pos (x : V) : 0 ≤ weight G x := by unfold weight; positivity

variable {G}

omit [DecidableEq V] in
theorem large (h : 3 ≤ G.minDegree) (x : V) : 3 ≤ G.degree x :=
  h.trans (G.minDegree_le_degree x)

omit [DecidableEq V] in
theorem weight_bounds (h : 3 ≤ G.minDegree) (x : V) :
    2 * weight G x ≤ 1 ∧ weight G x ≤ 2 * (G.degree x : ℝ)⁻¹ := by
  have hh := large h x
  have hd : (2 : ℝ) ≤ (G.degree x - 1 : ℕ) := by exact_mod_cast (show 2 ≤ G.degree x - 1 by omega)
  have he : (0 : ℝ) < G.degree x := by exact_mod_cast (show 0 < G.degree x by omega)
  have hf : (0 : ℝ) < (G.degree x - 1 : ℕ) := by linarith
  unfold weight
  rw [← div_eq_mul_inv,div_le_iff₀ hf,one_mul,← div_eq_mul_inv,le_div_iff₀ he,
    inv_mul_le_iff₀ hf]
  exact ⟨hd,by exact_mod_cast (show G.degree x ≤ (G.degree x - 1) * 2 by omega)⟩

theorem same_balanced (h : 3 ≤ G.minDegree) : Balanced (same G) := by
  have row (a : G.Dart) : ∑ b, same G a b = 1 := by
    have hh := large h a.fst
    have hd : (G.degree a.fst : ℝ) ≠ 0 := by exact_mod_cast (show G.degree a.fst ≠ 0 by omega)
    simp only [same,of_apply,← sum_filter,sum_const,nsmul_eq_mul,
      dart_fst_fiber_card_eq_degree,mul_inv_cancel₀ hd]
  refine ⟨?_,row,?_⟩
  · intro a b
    simp only [same,of_apply]
    split <;> positivity
  · intro a
    rw [← row a]
    apply sum_congr rfl
    intro b _
    by_cases he : b.fst = a.fst
    · simp [same,he]
      exact congrArg (fun x => G.degree x) he
    · simp [same,he,Ne.symm he]

theorem block_row (h : 3 ≤ G.minDegree) (a : G.Dart) : ∑ b, block G a b = 1 := by
  have hh := large h a.fst
  have hd : ((G.degree a.fst - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show G.degree a.fst - 1 ≠ 0 by omega)
  have he : univ.filter (fun b : G.Dart => b ≠ a ∧ b.fst = a.fst) =
      (univ.filter (fun b : G.Dart => b.fst = a.fst)).erase a := by
    ext; simp
  simp only [block,of_apply,← sum_filter,sum_const,nsmul_eq_mul,he]
  rw [card_erase_of_mem (by simp),dart_fst_fiber_card_eq_degree]
  exact mul_inv_cancel₀ hd

theorem trans_balanced (h : 3 ≤ G.minDegree) : Balanced (transition G) := by
  constructor
  · intro a b
    simp only [transition,block,of_apply]
    split
    · apply weight_pos
    · exact le_rfl
  · intro a
    exact block_row h a.symm
  · intro b
    change ∑ a, block G (rev G a) b = _
    rw [(rev G).sum_comp (fun a => block G a b),← block_row h b]
    exact sum_congr rfl fun a _ => block_symm G _ _

theorem intersect (h : 3 ≤ G.minDegree) (a b : G.Dart) :
    block G a b ≤ 2 * ((transition G)ᵀ * transition G) a b := by
  by_cases hb : b ≠ a ∧ b.fst = a.fst
  · have hv : block G a b = weight G a.fst := if_pos hb
    let w := weight G a.fst
    have eq (i : G.Dart) : block G i a * block G i b =
        block G a i * w - (if i = b then w^2 else 0) := by
      rw [block_symm G i a]
      by_cases hi : i = b
      · subst i; rw [hv]; simp [block,w,pow_two]
      rw [if_neg hi,sub_zero]
      by_cases hj : i ≠ a ∧ i.fst = a.fst
      · have hk : block G i b = w := by
          simp [block,hj.2,hb.2,Ne.symm hi,w]
        rw [hk]
      · simp [block,hj]
    rw [hv,Matrix.mul_apply]
    change w ≤ 2 * ∑ i, block G (rev G i) a * block G (rev G i) b
    rw [(rev G).sum_comp (fun i => block G i a * block G i b)]
    simp_rw [eq]
    rw [sum_sub_distrib,← sum_mul,block_row h]
    simp only [sum_ite_eq',mem_univ,if_true]
    have hn : 0 ≤ w := weight_pos G _
    have hl : 2*w ≤ 1 := (weight_bounds h a.fst).1
    nlinarith
  · have hz : block G a b = 0 := if_neg hb
    rw [hz]
    exact mul_nonneg (by norm_num) (((trans_balanced h).flip.comp (trans_balanced h)).pos a b)

def dart_turn (h : 3 ≤ G.minDegree) : Turn (transition G) where
  rev := rev G
  inv := Dart.symm_symm
  back := by
    intro a b
    change block G a.symm.symm b.symm = block G b.symm a
    rw [Dart.symm_symm,block_symm]
  stoch := trans_balanced h
  shared := by
    intro a b
    change block G a.symm.symm b ≤ _
    rw [Dart.symm_symm]
    exact intersect h a b

variable (G) (F : SimpleGraph V) [DecidableRel F.Adj]

def live : Kernel G.Dart :=
  cut (fun a : G.Dart => F.Adj a.fst a.snd) (transition G)

variable {G F}

def live_flow (h : 3 ≤ G.minDegree) (F : SimpleGraph V) [DecidableRel F.Adj] :
    Flow (live G F) :=
  cut_flow (fun a : G.Dart => F.Adj a.fst a.snd) (dart_turn h)
    (fun _ => ⟨Adj.symm,Adj.symm⟩)

theorem both_edges {a b : G.Dart} (hp : 0 < live G F a b) :
    F.Adj a.fst a.snd ∧ F.Adj b.fst b.snd := by
  by_contra hn
  have hz : live G F a b = 0 := if_neg hn
  exact (ne_of_gt hp) hz

theorem supported {a b : G.Dart} (hp : 0 < live G F a b) :
    b.fst = a.snd ∧ b.snd ≠ a.fst ∧ live G F a b = weight G b.fst := by
  have he : live G F a b = transition G a b := if_pos (both_edges hp)
  rw [he] at hp ⊢
  have hh : b ≠ a.symm ∧ b.fst = a.symm.fst := by
    by_contra hn
    have hz : transition G a b = 0 := if_neg hn
    exact (ne_of_gt hp) hz
  refine ⟨hh.2,fun hx => hh.1 (Dart.ext _ _ (Prod.ext hh.2 hx)),?_⟩
  change block G a.symm b = _
  rw [show block G a.symm b = weight G a.symm.fst from if_pos hh,hh.2]


theorem split_step (h : 3 ≤ G.minDegree) {a b : G.Dart} {n : ℕ}
    (hp : 0 < (live G F^(n+1)) a b) :
    ∃ c, 0 < live G F a c ∧ 0 < (live G F^n) c b := by
  rw [pow_succ',Matrix.mul_apply] at hp
  by_contra hn
  apply (not_le_of_gt hp)
  apply sum_nonpos
  intro c _
  have g := live_flow h F
  by_cases hc : 0 < live G F a c
  · have hb : (live G F^n) c b ≤ 0 := le_of_not_gt (fun he => hn ⟨c,hc,he⟩)
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hb
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) (g.power_pos n c b)

def Long (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ x (p : H.Walk x x), p.IsCycle → 2*r < p.length

variable {r : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem detour (g : Long G r) {x y : V} (h : G.Adj x y) (p : G.Walk y x)
    (miss : s(x,y) ∉ p.edges) : 2*r < p.length + 1 := by
  have hh := g x (.cons h p.bypass) ((Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath,fun he => miss (p.edges_bypass_subset he)⟩)
  rw [Walk.length_cons] at hh
  exact hh.trans_le (Nat.add_le_add_right p.length_bypass_le _)

omit [Fintype V] [DecidableRel G.Adj] in
theorem extend (g : Long G r) {x y z u : V} (h : G.Adj x y) (k : G.Adj y z)
    (hx : z ≠ x) (p : G.Walk z u) (miss : y ∉ p.support) (len : p.length+2 ≤ 2*r) :
    x ∉ (Walk.cons k p).support := by
  rw [Walk.support_cons,List.mem_cons]
  rintro (he | he)
  · exact h.ne he
  let q := p.takeUntil x he
  have hh : s(x,y) ∉ (Walk.cons k q).edges := by
    rw [Walk.edges_cons,List.mem_cons]
    rintro (hs | hs)
    · rcases Sym2.eq_iff.mp hs with hh | hh
      · exact h.ne hh.1
      · exact hx hh.1.symm
    · exact miss (p.support_takeUntil_subset he (q.snd_mem_support_of_mem_edges hs))
  have hl := detour g h _ hh
  rw [Walk.length_cons] at hl
  have hq : q.length ≤ p.length := p.length_takeUntil_le he
  omega

theorem short_path (h : 3 ≤ G.minDegree) (g : Long F r) {n : ℕ}
    (len : n+1 ≤ 2*r) {a b : G.Dart} (hp : 0 < (live G F^(n+1)) a b) :
    ∃ p : F.Walk a.snd b.fst, p.length = n ∧ a.fst ∉ p.support := by
  induction n generalizing a with
  | zero =>
    rw [zero_add,pow_one] at hp
    rw [(supported hp).1]
    exact ⟨.nil,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,hb⟩ := split_step h hp
    obtain ⟨he,hx,_⟩ := supported hc
    obtain ⟨p,hl,hm⟩ := ih (by omega) hb
    have k : F.Adj a.snd c.snd := he ▸ (both_edges hc).2
    rw [he] at hm
    exact ⟨.cons k p,by simp [hl],extend g (both_edges hc).1 k hx p hm (by omega)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem fork (g : Long G r) {x y z u : V} (h : G.Adj x y) (k : G.Adj x z)
    (p : G.Walk y u) (q : G.Walk z u) (hp : x ∉ p.support) (hq : x ∉ q.support)
    (len : p.length + q.length + 2 ≤ 2*r) : y = z := by
  by_contra ne
  have hh : s(x,y) ∉ (p.append (Walk.cons k q).reverse).edges := by
    rw [Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse,
      Walk.edges_cons,List.mem_cons]
    rintro (hs | hs | hs)
    · exact hp (p.fst_mem_support_of_mem_edges hs)
    · rcases Sym2.eq_iff.mp hs with he | he
      · exact ne he.2
      · exact k.ne he.1
    · exact hq (q.fst_mem_support_of_mem_edges hs)
  have hl := detour g h _ hh
  rw [Walk.length_append,Walk.length_reverse,Walk.length_cons] at hl
  omega

theorem unique_step (h : 3 ≤ G.minDegree) (g : Long F r) {a b c d : G.Dart}
    {n : ℕ} (len : n+1 ≤ r)
    (hc : 0 < live G F a c) (hb : 0 < (live G F^(n+1)) c b)
    (hd : 0 < live G F a d) (he : 0 < (live G F^(n+1)) d b) : c = d := by
  have eq := (supported hc).1.trans (supported hd).1.symm
  obtain ⟨p,hl,hm⟩ := short_path h g (by omega : n+1 ≤ 2*r) hb
  obtain ⟨q,hk,hn⟩ := short_path h g (by omega : n+1 ≤ 2*r) he
  rw [eq] at hm
  have adj : F.Adj d.fst c.snd := eq ▸ (both_edges hc).2
  exact Dart.ext _ _ (Prod.ext eq (fork g adj (both_edges hd).2 p q hm hn (by omega)))


theorem spread (h : 3 ≤ G.minDegree) (g : Long F r) {n : ℕ} (len : n ≤ r)
    (a b : G.Dart) : 2^n * (live G F^(n+1)) a b ≤ weight G b.fst := by
  induction n generalizing a with
  | zero =>
    rw [zero_add,pow_one,pow_zero,one_mul]
    by_cases hp : 0 < live G F a b
    · exact (supported hp).2.2.le
    · exact (le_of_not_gt hp).trans (weight_pos G _)
  | succ n ih =>
    by_cases hp : 0 < (live G F^(n+1+1)) a b
    · obtain ⟨c,hc,hb⟩ := split_step h hp
      rw [pow_succ' (live G F),Matrix.mul_apply,sum_eq_single_of_mem c (mem_univ c)]
      · have hh : 2 * live G F a c ≤ 1 := by
          rw [(supported hc).2.2]
          exact (weight_bounds h c.fst).1
        rw [pow_succ]
        calc
          _ = 2*live G F a c * (2^n * (live G F^(n+1)) c b) := by ring
          _ ≤ 2^n * (live G F^(n+1)) c b :=
            mul_le_of_le_one_left (by positivity) hh
          _ ≤ _ := ih (by omega) c
      · intro d _ hd
        have s := live_flow h F
        by_cases hp' : live G F a d = 0
        · rw [hp',zero_mul]
        by_cases hq : (live G F^(n+1)) d b = 0
        · rw [hq,mul_zero]
        exact (hd (unique_step h g len ((s.pos a d).lt_of_ne (Ne.symm hp'))
          ((s.power_pos _ d b).lt_of_ne (Ne.symm hq)) hc hb)).elim
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hp)).trans
        (weight_pos G _)

theorem spread_longer (h : 3 ≤ G.minDegree) (g : Long F r) {i : ℕ} (hi : r < i)
    (a b : G.Dart) : 2^r * (live G F^i) a b ≤ weight G b.fst := by
  let s := live_flow h F
  rw [show i = i-(r+1)+(r+1) by omega,pow_add,Matrix.mul_apply,mul_sum]
  calc
    _ ≤ ∑ j, (live G F^(i-(r+1))) a j * weight G b.fst := by
      apply sum_le_sum
      intro j _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (spread h g le_rfl j b) (s.power_pos _ a j)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (weight_pos G _) (rows_power
        (fun a : G.Dart => F.Adj a.fst a.snd) (trans_balanced h) (i-(r+1)) a)

theorem returns (h : 3 ≤ G.minDegree) (g : Long F r) (i : ℕ) (hi : 0 < i)
    (a b : G.Dart) : mask (fun d : G.Dart => d.fst) (live G F^i) a b ≤
      (2 / 2^r) * same G a b := by
  by_cases hh : a.fst = b.fst
  · have eq : same G a b = (G.degree b.fst : ℝ)⁻¹ := by
      simp only [same,of_apply,hh,if_true]
      rw [show G.degree a.fst = G.degree b.fst from congrArg (fun x => G.degree x) hh]
    simp only [mask,of_apply,hh,if_true,eq]
    by_cases hri : r < i
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact (spread_longer h g hri a b).trans (weight_bounds h b.fst).2
    · have hp : (live G F^i) a b ≤ 0 := by
        apply le_of_not_gt
        intro he
        cases i with
        | zero => omega
        | succ n =>
          obtain ⟨p,_,hm⟩ := short_path h g (by omega : n+1 ≤ 2*r) he
          rw [hh] at hm
          exact hm p.end_mem_support
      exact hp.trans (by positivity)
  · simp [mask,same,hh,Ne.symm hh]

end
end Erdos64.Walks
