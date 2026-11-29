import Lower
import Core
import Kneser231319Triangle000Packed
import Kneser231319Triangle001Packed
import Kneser231319Triangle010Packed
import Kneser231319Triangle011Packed
import Kneser231319Triangle012Packed
import Kneser231319Star000Packed
import Kneser231319Star001Packed
import Kneser231319Star010Packed
import Kneser231319Star011Packed
import Kneser231319Star012Packed

namespace OMA.S_mo_231319
open Kneser231319Search Kneser231319Search.Packed

private theorem fit_assigned {p : List Nat} {f : Nat → Nat} (hc : Holds f (initial p))
    {a b c x y z : Nat} (ha : f a = x) (hbb : f b = y) (hcc : f c = z)
    {s : Board} (h : ∀ i ∈ keys, (i,atSlot s i) ∈ assign c z (assign b y (assign a x (initial p)))) :
    Fits f s := by
  rw [← ha,← hbb,← hcc] at h
  have h₁ := assign_preserves a hc (initial_valid p)
  have h₂ := assign_preserves b h₁.1 h₁.2
  have h₃ := assign_preserves c h₂.1 h₂.2
  exact fun i hi => h₃.1 _ _ (h i hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeTriangle000 : ∀ i ∈ keys, (i,atSlot (Triangle000.state0.headD 0) i) ∈
    assign 200 0 (assign 208 0 (assign 224 0 (initial trianglePairs))) := by
  decide +kernel

private theorem rejectTriangle000 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial trianglePairs))
    (hh : (c 224,c 208,c 200) = ((0,0,0) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeTriangle000
  exact Triangle000.noFit hc hb ⟨Triangle000.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeTriangle001 : ∀ i ∈ keys, (i,atSlot (Triangle001.state0.headD 0) i) ∈
    assign 200 1 (assign 208 0 (assign 224 0 (initial trianglePairs))) := by
  decide +kernel

private theorem rejectTriangle001 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial trianglePairs))
    (hh : (c 224,c 208,c 200) = ((0,0,1) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeTriangle001
  exact Triangle001.noFit hc hb ⟨Triangle001.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeTriangle010 : ∀ i ∈ keys, (i,atSlot (Triangle010.state0.headD 0) i) ∈
    assign 200 0 (assign 208 1 (assign 224 0 (initial trianglePairs))) := by
  decide +kernel

private theorem rejectTriangle010 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial trianglePairs))
    (hh : (c 224,c 208,c 200) = ((0,1,0) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeTriangle010
  exact Triangle010.noFit hc hb ⟨Triangle010.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeTriangle011 : ∀ i ∈ keys, (i,atSlot (Triangle011.state0.headD 0) i) ∈
    assign 200 1 (assign 208 1 (assign 224 0 (initial trianglePairs))) := by
  decide +kernel

private theorem rejectTriangle011 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial trianglePairs))
    (hh : (c 224,c 208,c 200) = ((0,1,1) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeTriangle011
  exact Triangle011.noFit hc hb ⟨Triangle011.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeTriangle012 : ∀ i ∈ keys, (i,atSlot (Triangle012.state0.headD 0) i) ∈
    assign 200 2 (assign 208 1 (assign 224 0 (initial trianglePairs))) := by
  decide +kernel

private theorem rejectTriangle012 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial trianglePairs))
    (hh : (c 224,c 208,c 200) = ((0,1,2) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeTriangle012
  exact Triangle012.noFit hc hb ⟨Triangle012.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeStar000 : ∀ i ∈ keys, (i,atSlot (Star000.state0.headD 0) i) ∈
    assign 176 0 (assign 208 0 (assign 224 0 (initial starPairs))) := by
  decide +kernel

private theorem rejectStar000 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial starPairs))
    (hh : (c 224,c 208,c 176) = ((0,0,0) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeStar000
  exact Star000.noFit hc hb ⟨Star000.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeStar001 : ∀ i ∈ keys, (i,atSlot (Star001.state0.headD 0) i) ∈
    assign 176 1 (assign 208 0 (assign 224 0 (initial starPairs))) := by
  decide +kernel

private theorem rejectStar001 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial starPairs))
    (hh : (c 224,c 208,c 176) = ((0,0,1) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeStar001
  exact Star001.noFit hc hb ⟨Star001.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeStar010 : ∀ i ∈ keys, (i,atSlot (Star010.state0.headD 0) i) ∈
    assign 176 0 (assign 208 1 (assign 224 0 (initial starPairs))) := by
  decide +kernel

private theorem rejectStar010 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial starPairs))
    (hh : (c 224,c 208,c 176) = ((0,1,0) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeStar010
  exact Star010.noFit hc hb ⟨Star010.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeStar011 : ∀ i ∈ keys, (i,atSlot (Star011.state0.headD 0) i) ∈
    assign 176 1 (assign 208 1 (assign 224 0 (initial starPairs))) := by
  decide +kernel

private theorem rejectStar011 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial starPairs))
    (hh : (c 224,c 208,c 176) = ((0,1,1) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeStar011
  exact Star011.noFit hc hb ⟨Star011.state0.headD 0,by decide +kernel,hf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem bridgeStar012 : ∀ i ∈ keys, (i,atSlot (Star012.state0.headD 0) i) ∈
    assign 176 2 (assign 208 1 (assign 224 0 (initial starPairs))) := by
  decide +kernel

private theorem rejectStar012 {c : Nat → Fin 8} (hc : Compatible (fun i => (c i).val))
    (hb : Bounded (fun i => (c i).val))
    (h : Holds (fun i => (c i).val) (initial starPairs))
    (hh : (c 224,c 208,c 176) = ((0,1,2) : Fin 8 × Fin 8 × Fin 8)) : False := by
  have ha := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.1.val) hh
  have hbb := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.1.val) hh
  have hcc := congrArg (fun q : Fin 8 × Fin 8 × Fin 8 => q.2.2.val) hh
  have hf := fit_assigned h ha hbb hcc bridgeStar012
  exact Star012.noFit hc hb ⟨Star012.state0.headD 0,by decide +kernel,hf⟩

/-- The ten checked finite certificates rule out an independent set of size 223. -/
theorem upper222 {S : Finset Vertex} (hS : independent S) : S.card ≤ 222 := by
  by_contra! hbig
  obtain ⟨R,hR,hfull,ps,hps,hpairs⟩ := normalized_family hS hbig
  obtain ⟨c,hc,hb,h,hcase⟩ := canonical_model hR hfull ps hps hpairs
  rcases hps with rfl | rfl
  · simp only [centerCases,List.mem_cons,List.not_mem_nil,or_false] at hcase
    rcases hcase with hcase | hcase | hcase | hcase | hcase
    · exact rejectTriangle000 hc hb h hcase
    · exact rejectTriangle001 hc hb h hcase
    · exact rejectTriangle010 hc hb h hcase
    · exact rejectTriangle011 hc hb h hcase
    · exact rejectTriangle012 hc hb h hcase
  · have hn : starPairs ≠ trianglePairs := by decide +kernel
    simp only [if_neg hn,centerCases,List.mem_cons,List.not_mem_nil,or_false] at hcase
    rcases hcase with hcase | hcase | hcase | hcase | hcase
    · exact rejectStar000 hc hb h hcase
    · exact rejectStar001 hc hb h hcase
    · exact rejectStar010 hc hb h hcase
    · exact rejectStar011 hc hb h hcase
    · exact rejectStar012 hc hb h hcase

#print axioms upper222
end OMA.S_mo_231319


namespace OMA

/-- Alpha is exactly 222 in the 560-vertex graph. -/
theorem solution : IsGreatest
    {n : ℕ | ∃ S : Finset S_mo_231319.Vertex, S_mo_231319.independent S ∧ S.card = n} 222 := by
  refine ⟨S_mo_231319.lower,?_⟩
  rintro n ⟨S,hi,hs⟩
  exact hs ▸ S_mo_231319.upper222 hi

#print axioms solution
end OMA
