import CubicGraft
import BurningLegalization

/-! Any bounded-level attachment kit yields short burning covers on the graft. -/
namespace CubicAttachment.GraftBurning
open Finset SimpleGraph Graft
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable (K : Kit)
variable {k : ℕ}

abbrev V (k : ℕ) := VT K K k
abbrev G (k : ℕ) := net K K k
abbrev path (i : Fin (k+1)) : V K k := coreV K K (pathSupport i)
abbrev cent (i : Fin k) : V K k := coreV K K (center i)
abbrev extS (i : Fin k) : V K k := coreV K K (extraSupport i)

private theorem pc_left (i : Fin k) : (G K k).Adj (path K i.castSucc) (cent K i) := Or.inl rfl
private theorem pc_right (i : Fin k) : (G K k).Adj (cent K i) (path K i.succ) := Or.inr rfl
private theorem pc_extra (i : Fin k) : (G K k).Adj (extS K i) (cent K i) := rfl

private theorem forward (d : ℕ) (i j : Fin (k+1)) (h : j.val=i.val+d) :
    ∃ p : (G K k).Walk (path K i) (path K j),p.length≤2*d := by
  induction d generalizing i j with
  | zero =>
    have e : j=i := Fin.ext (by omega)
    subst j
    exact ⟨.nil,by simp [Walk.length]⟩
  | succ d ih =>
    let l : Fin k := ⟨i.val,by have := j.isLt; omega⟩
    have I : l.castSucc=i := Fin.ext rfl
    obtain ⟨p,hp⟩ := ih l.succ j (by change j.val = i.val+1+d; omega)
    have H := pc_left K l
    rw [I] at H
    exact ⟨.cons H (.cons (pc_right K l) p),by simp only [Walk.length_cons]; omega⟩

private theorem path_walk (i j : Fin (k+1)) :
    ∃ p : (G K k).Walk (path K i) (path K j),p.length≤2*((i.val-j.val)+(j.val-i.val)) := by
  by_cases h : i.val≤j.val
  · obtain ⟨p,L⟩ := forward K (j.val-i.val) i j (by omega)
    exact ⟨p,by omega⟩
  · obtain ⟨p,L⟩ := forward K (i.val-j.val) j i (by omega)
    refine ⟨p.reverse,?_⟩
    rw [Walk.length_reverse]
    omega

private theorem core_walk (u : Core k) :
    ∃ j : Fin (k+1),∃ p : (G K k).Walk (coreV K K u) (path K j),p.length≤2 := by
  rcases u with a|(i|i)
  · exact ⟨a,.nil,by simp [Walk.length]⟩
  · exact ⟨i.succ,.cons (pc_extra K i) (.cons (pc_right K i) .nil),by simp [Walk.length]⟩
  · exact ⟨i.succ,.cons (pc_right K i) .nil,by simp [Walk.length]⟩

private theorem kit_walk (u : Fin K.size) : ∃ p : K.G.Walk u K.port,p.length≤K.level u := by
  induction n : K.level u using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases q : u=K.port
    · subst u; exact ⟨.nil,by simp [Walk.length]⟩
    · obtain ⟨a,lt⟩ := K.parent_spec u q
      obtain ⟨p,hp⟩ := ih (K.level (K.parent u)) (n ▸ lt) _ rfl
      have s : K.G.Adj u (K.parent u) := K.aSymm a
      exact ⟨.cons s p,by simp only [Walk.length_cons]; omega⟩

private def largeHom (k : ℕ) : K.G →g G K k := ⟨largeV K K,fun h=>h⟩
private def twigHom (i : Twig k) : K.G →g G K k := ⟨twigV K K i,fun h=>⟨rfl,h⟩⟩

private theorem to_path {B : ℕ} (h : ∀u : Fin K.size,K.level u≤B) (v : V K k) :
    ∃ i : Fin (k+1),∃ p : (G K k).Walk v (path K i),p.length≤B+3 := by
  rcases v with v|(a|⟨j,a⟩)
  · obtain ⟨i,p,L⟩ := core_walk K v
    exact ⟨i,p,le_trans L (by omega)⟩
  · obtain ⟨w,W⟩ := kit_walk K a
    have M : (G K k).Adj ((largeHom K k) K.port) (path K 0) := ⟨rfl,rfl⟩
    let x := (w.map (largeHom K k)).append (.cons M .nil)
    have U : x.length≤B+3 := by
      have A := h a
      dsimp only [x]
      rw [Walk.length_append,Walk.length_map,Walk.length_cons]
      try rw [Walk.length_nil]
      omega
    exact ⟨0,x,U⟩
  · obtain ⟨i,p,L⟩ := core_walk K (supportOf j)
    obtain ⟨w,W⟩ := kit_walk K a
    have M : (G K k).Adj ((twigHom K j) K.port) (coreV K K (supportOf j)) := ⟨rfl,rfl⟩
    let x := (w.map (twigHom K j)).append (.cons M p)
    have U : x.length≤B+3 := by
      have A := h a
      dsimp only [x]
      rw [Walk.length_append,Walk.length_map,Walk.length_cons]
      try rw [Walk.length_nil]
      omega
    exact ⟨i,x,U⟩

theorem radius_bound (k B : ℕ) (h : ∀u : Fin K.size,K.level u≤B) :
    BurningUpper.HasRadius (G K k) (k+B+4) := by
  let center : Fin (k+1) := ⟨k/2,by omega⟩
  refine ⟨path K center,fun v=>?_⟩
  obtain ⟨i,p,hp⟩ := to_path K h v
  obtain ⟨q,hq⟩ := path_walk K i center
  have L := (p.append q).edist_le
  rw [Walk.length_append] at L
  have D : q.length≤k+1 := by
    have iH := i.isLt
    dsimp [center] at hq
    omega
  have P : p.length+q.length≤k+B+4 := by omega
  exact L.trans (by exact_mod_cast P)

theorem square_burn (r B : ℕ) (pos : 0<r) (h : ∀u : Fin K.size,K.level u≤B) :
    BurningUpper.BurnsIn (G K (r*r)) (3*r+B+5) := by
  let f (t : Fin (3*r+B+5)) : V K (r*r) :=
    if active : t.val≤r then
      path K ⟨t.val*r,by have L:=Nat.mul_le_mul_right r active; omega⟩
    else path K 0
  refine ⟨f,fun v=>?_⟩
  obtain ⟨i,p,hp⟩ := to_path K h v
  have ile : i.val≤r*r := by have H := i.isLt; omega
  have b : i.val/r≤r := (Nat.div_le_iff_le_mul_add_pred pos).mpr (by omega)
  let t : Fin (3*r+B+5) := ⟨i.val/r,by omega⟩
  let j : Fin (r*r+1) := ⟨(i.val/r)*r,by have L:=Nat.mul_le_mul_right r b; omega⟩
  have eq : f t=path K j := by simp [f,t,j,b]
  have Q := Nat.div_add_mod i.val r
  have F : r*(i.val/r)=j.val := Nat.mul_comm _ _
  rw [F] at Q
  have Z := Nat.mod_lt i.val pos
  obtain ⟨p',hp'⟩ := path_walk K i j
  have w := (p.append p').edist_le
  rw [Walk.length_append] at w
  have len : p.length+p'.length≤3*r+B+5-1-t.val := by
    have I : t.val≤r := b
    omega
  refine ⟨t,?_⟩
  rw [eq]
  exact w.trans (by exact_mod_cast len)

theorem square_legal (r B : ℕ) (pos : 0<r) (h : ∀u : Fin K.size,K.level u≤B) :
    ∃ c≤3*r+B+5,∃ f : Fin c→V K (r*r),
      BurningForts.CoverPlan (G K (r*r)) f ∧ BurningForts.LegalPrefix (G K (r*r)) f c :=
  BurningForts.legalize_edist (G K (r*r)) (Graft.connected K K _) (square_burn K r B pos h)

#print axioms radius_bound
#print axioms square_legal
end CubicAttachment.GraftBurning
