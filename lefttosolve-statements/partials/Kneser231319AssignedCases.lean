import Kneser231319Search

namespace Kneser231319Search

private theorem assign_preserves {f : Nat → Nat} {ds : Domains} (a : Nat)
    (hd : Holds f ds) (hv : ValidKeys ds) :
    Holds f (assign a (f a) ds) ∧ ValidKeys (assign a (f a) ds) := by
  constructor <;> intro b e h
  all_goals
    obtain ⟨⟨c,g⟩,hm,he⟩ := List.mem_map.mp h
    simp only [beq_iff_eq] at he
    split at he
    · next hs =>
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      subst a
      first | (solve | simp) | exact hv _ _ hm
    · obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact hd _ _ hm | exact hv _ _ hm

theorem initial_valid (ps : List Nat) : ValidKeys (initial ps) := by
  intro a d h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have e : i = a := congrArg Prod.fst he
  exact e ▸ hi

/-- Three externally chosen centers restrict the domain without losing the
assignment being tested. -/
theorem sound_after_three_assigns {f : Nat → Nat} {ds : Domains}
    (h : Holds f ds) (hv : ValidKeys ds) (hc : Compatible f) (hb : Bounded f)
    {a b c x y z : Nat} (ha : f a = x) (hbb : f b = y) (hcc : f c = z)
    (fuel : Nat) :
    search fuel (assign c z (assign b y (assign a x ds))) = true := by
  rw [← ha,← hbb,← hcc]
  have h1 := assign_preserves a h hv
  have h2 := assign_preserves b h1.1 h1.2
  have h3 := assign_preserves c h2.1 h2.2
  exact search_sound _ _ h3.1 h3.2 hc hb

def trianglePairs : List Nat := [24,40,48]
def starPairs : List Nat := [24,40,72]

theorem triangle_forced_slots : (224,7) ∈ initial trianglePairs ∧
    (208,7) ∈ initial trianglePairs ∧ (200,7) ∈ initial trianglePairs := by
  decide +kernel

theorem star_forced_slots : (224,7) ∈ initial starPairs ∧
    (208,7) ∈ initial starPairs ∧ (176,7) ∈ initial starPairs := by
  decide +kernel

private theorem seven_testBit {n : Nat} (hn : n < 8) (h : Nat.testBit 7 n = true) :
    n < 3 := by
  have htest : ∀ x : Fin 8, Nat.testBit 7 x.val = true → x.val < 3 := by decide +kernel
  exact htest ⟨n,hn⟩ h

theorem triangle_centers_small {f : Nat → Nat} (h : Holds f (initial trianglePairs)) (hb : Bounded f) :
    f 224 < 3 ∧ f 208 < 3 ∧ f 200 < 3 := by
  obtain ⟨h1,h2,h3⟩ := triangle_forced_slots
  exact ⟨seven_testBit (hb _) (h _ _ h1),seven_testBit (hb _) (h _ _ h2),
    seven_testBit (hb _) (h _ _ h3)⟩

theorem star_centers_small {f : Nat → Nat} (h : Holds f (initial starPairs)) (hb : Bounded f) :
    f 224 < 3 ∧ f 208 < 3 ∧ f 176 < 3 := by
  obtain ⟨h1,h2,h3⟩ := star_forced_slots
  exact ⟨seven_testBit (hb _) (h _ _ h1),seven_testBit (hb _) (h _ _ h2),
    seven_testBit (hb _) (h _ _ h3)⟩

#print axioms sound_after_three_assigns
#print axioms triangle_centers_small
#print axioms star_centers_small
end Kneser231319Search
