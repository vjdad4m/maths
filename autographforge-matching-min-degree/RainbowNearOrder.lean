import RainbowExtension
import BookTail

namespace RainbowNearOrder
open SimpleGraph Finset RainbowExtension
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem chooseColors [DecidableEq V] {x y a b c : V}
    (xy : x≠y) (ax : a≠x) (ay : a≠y) (bx : b≠x) (byy : b≠y)
    (cx : c≠x) (cy : c≠y) (ba : b≠a) (ca : c≠a)
    (xa : G.Adj x a) (ya : G.Adj y a) (xb : G.Adj x b) (yc : G.Adj y c) :
    Rainbow G (fun v=>if v=x ∨ v=y then none else if v=a then some (0:Fin 2) else some 1) := by
  intro v hv i
  have he : v=x ∨ v=y := by
    by_contra hn
    simp only [if_neg hn] at hv
    split at hv <;> contradiction
  rcases he with rfl|rfl <;> fin_cases i
  · exact ⟨a,xa,by simp [ax,ay]⟩
  · exact ⟨b,xb,by simp [bx,byy,ba]⟩
  · exact ⟨a,ya,by simp [ax,ay]⟩
  · exact ⟨c,yc,by simp [cx,cy,ca]⟩

/-- Two vertices can be left blank when they share one colored neighbor
and each has another colored neighbor. The other neighbors may coincide. -/
theorem gap {x y a b c : V}
    (xy : x≠y) (ax : a≠x) (ay : a≠y) (bx : b≠x) (byy : b≠y)
    (cx : c≠x) (cy : c≠y) (ba : b≠a) (ca : c≠a)
    (xa : G.Adj x a) (ya : G.Adj y a) (xb : G.Adj x b) (yc : G.Adj y c) :
    rainbowNumber G 2+2≤Fintype.card V := by
  classical
  let r (v : V) : Option (Fin 2) :=
    if v=x ∨ v=y then none else if v=a then some 0 else some 1
  have h : Rainbow G r := chooseColors G xy ax ay bx byy cx cy ba ca xa ya xb yc
  have cwt : weight r+2=Fintype.card V := by
    have same : univ.filter (fun v=>r v≠none)=(univ \ ({x,y} : Finset V)) := by
      ext v
      by_cases e : v=x ∨ v=y
      · rcases e with rfl|rfl <;> simp [r]
      · simp only [mem_filter, mem_univ, true_and,mem_sdiff,mem_insert,mem_singleton, e,not_false_eq_true,
          if_false,r]
        split <;> simp
    rw [weight,same]
    have hc : ({x,y}:Finset V).card=2 := by simp [xy]
    rw [card_sdiff,inter_univ,hc,card_univ]
    have lb : 2≤Fintype.card V := by simpa [hc] using card_le_card (subset_univ ({x,y}:Finset V))
    omega
  have le : rainbowNumber G 2≤weight r :=
    Nat.sInf_le (s:={n | ∃ t : V→Option (Fin 2), Rainbow G t ∧ weight t=n}) ⟨r,h,rfl⟩
  omega

theorem row5328 (bound : Fintype.card V≤rainbowNumber G 2+1) : BookTail.Chordal G := by
  intro k hk h
  obtain ⟨f,cycle⟩ := h
  let p : Fin k := ⟨0,by omega⟩
  let q : Fin k := ⟨2,by omega⟩
  let u : Fin k := ⟨1,by omega⟩
  let v : Fin k := ⟨k-1,by omega⟩
  let w : Fin k := ⟨3,by omega⟩
  have ne (i j : Fin k) (h : i.val≠j.val) : f i≠f j :=
    f.injective.ne fun e=>h (congrArg Fin.val e)
  have bd := gap G (ne p q (by simp [p,q,u,v,w])) (ne u p (by simp [p,q,u,v,w])) (ne u q (by simp [p,q,u,v,w]))
    (ne v p (by dsimp [v,p]; omega)) (ne v q (by dsimp [v,q]; omega))
    (ne w p (by dsimp [p,q,u,v,w]; omega)) (ne w q (by dsimp [p,q,u,v,w]; omega))
    (ne v u (by dsimp [v,u]; omega)) (ne w u (by dsimp [p,q,u,v,w]; omega))
    ((cycle p u).mpr (Or.inl rfl)) ((cycle q u).mpr (Or.inr (Or.inl rfl)))
    ((cycle p v).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,by dsimp [v]; omega⟩))))
    ((cycle q w).mpr (Or.inl rfl))
  omega

private theorem cliqueFree (bound : Fintype.card V≤rainbowNumber G 2+1) : G.CliqueFree 4 := by
  by_contra h
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained _).mp h
  have ne (i j : Fin 4) (h : i≠j) : f i≠f j := f.injective.ne h
  have adj (i j : Fin 4) (h : i≠j) : G.Adj (f i) (f j) := f.toHom.map_adj h
  have bd := gap G (ne 0 1 (by decide)) (ne 2 0 (by decide)) (ne 2 1 (by decide))
    (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 0 (by decide)) (ne 3 1 (by decide))
    (ne 3 2 (by decide)) (ne 3 2 (by decide))
    (adj 0 2 (by decide)) (adj 1 2 (by decide)) (adj 0 3 (by decide)) (adj 1 3 (by decide))
  omega

theorem row5329 (bound : Fintype.card V≤rainbowNumber G 2+1) :
    BookTail.Chordal G ∧ G.CliqueFree 4 := ⟨row5328 G bound,cliqueFree G bound⟩

#print axioms row5328
#print axioms row5329
end RainbowNearOrder
