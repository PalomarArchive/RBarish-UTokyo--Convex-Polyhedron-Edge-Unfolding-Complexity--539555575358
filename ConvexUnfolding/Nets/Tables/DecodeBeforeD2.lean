module
public import ConvexUnfolding.Nets.Exterior.ExteriorDecode

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Decoding before the active-baseline rejection

AMB4.2 establishes D1,D3--D7 before H2a/AMB4.4 and the D2 baseline rejection.
This additive predicate exposes exactly those checks; it is not an assumed
correctness field of the constructor and no actual-mask claim is made here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionC ConvexUnfolding.SectionG
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- The literal decoder checks that precede D2 in the inverse proof. -/
def DecodeBeforeD2 (N : Nat) (e : List Bool) : Prop :=
  e.length=2697 ∧
  required0.all (fun d => bitEdge N e d)=true ∧
  FixedGuardData.guards.all (fun g =>
    treeParts 1797 (inGuard g) (selEdges N e (inGuard g))==some 2)=true ∧
  baselineRows.all (fun b =>
    treeParts 1797 (inBaseline b) (selEdges N e (inBaseline b))==some 1)=true ∧
  treeParts 1797 upperV (selEdges N e upperV)=some 3 ∧
  (let lu := labels 1797 (selEdges N e upperV)
   labAt lu (poFace N 0)≠labAt lu (poFace N 1) ∧
   labAt lu (poFace N 0)≠labAt lu (poFace N 2) ∧
   labAt lu (poFace N 1)≠labAt lu (poFace N 2)) ∧
  treeParts 1797 lowerV (selEdges N e lowerV)=some 6 ∧
  (let ll := labels 1797 (selEdges N e lowerV)
   (roots 1797 lowerV ll).all (fun r =>
     ((List.range 6).filter (fun a => labAt ll (lowerRim N a)==r)).length==1))=true ∧
  treeParts 1797 allV (selEdges N e allV)=some 3 ∧
  e.count true=1797

/-- The old decoder is exactly the preceding checks together with D2. -/
theorem decode_iff_beforeD2 (N : Nat) (e : List Bool) :
    decode N e=true ↔ DecodeBeforeD2 N e ∧
      baselineRows.all (fun b => !(b.1==0 || b.1==1) ||
        !bitEdge N e (edgeOf b.1 b.2))=true := by
  unfold decode DecodeBeforeD2
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq]
  grind only

/-- D1 is available before the active-baseline test. -/
theorem beforeD2_required {N : Nat} {e : List Bool} (h : DecodeBeforeD2 N e) :
    required0.all (fun d => bitEdge N e d)=true := h.2.1

/-- D4 is available before the active-baseline test. -/
theorem beforeD2_baseline {N : Nat} {e : List Bool} (h : DecodeBeforeD2 N e)
    (b : Nat × Nat) (hb : b∈baselineRows) :
    treeParts 1797 (inBaseline b) (selEdges N e (inBaseline b))=some 1 := by
  have hh := List.all_eq_true.mp h.2.2.2.1 b hb
  simpa only [beq_iff_eq] using hh

/-- The forest property needed for source duality does not require D2.
The body is the inherited decoder soundness argument with its unused D2,D3,D4
premises removed from the unpacking; all incidence and graph lemmas are reused. -/
theorem decodedForest_beforeD2 (N : Nat) (hN : 1≤N) (e : List Bool)
    (h : DecodeBeforeD2 N e) :
    DecodedForest N 1797 2697 (extEnds N) (port N) (portOuter N) e := by
  obtain ⟨hlen,hD1,_hD3,_hD4,hU,⟨hu01,hu02,hu12⟩,hL,hR,hA,hcount⟩ := h
  -- notation
  let esU := selEdges N e upperV
  let esL := selEdges N e lowerV
  let esA := selEdges N e allV
  let lu := labels 1797 esU
  let ll := labels 1797 esL
  let la := labels 1797 esA
  obtain ⟨hsU,_⟩ := treeParts_stable hU
  obtain ⟨hsL,_⟩ := treeParts_stable hL
  obtain ⟨hsA,hrA⟩ := treeParts_stable hA
  have hiL : LabInv esL ll := labels_inv 1797 esL
  have hiA : LabInv esA la := labels_inv 1797 esA
  have hpo : ∀ c, c<3 → poFace N c=(I0 (portIdx c)).1 := poFace_eq N hN
  -- the rim map
  let upperRim : Nat → Nat := fun a => (locEnds N (rimIdx N a)).1
  let rimFor : Nat → Nat := fun q =>
    ((List.range 6).find? (fun a => labAt ll (lowerRim N a)==labAt ll q)).getD 0
  let φ : Nat → Nat := fun q => if q<561 then labAt lu q else labAt lu (upperRim (rimFor q))
  have hφpair : ∀ p, p∈esA → φ p.1=φ p.2 := by
    intro p hp
    obtain ⟨x,hx,hb,hnp,hpi,rfl,_,_⟩ := sel_nonport N e allV p hp
    obtain ⟨_,_,hr⟩ := inc_spec x hx
    rcases hr with ⟨h,_⟩|⟨_,h12,h2,_,hrim,hnrim⟩
    · rw [hnp] at h; exact absurd h (by decide)
    cases hri : isRimB (E0 x)
    · rcases hnrim hri with hu|hl
      · have hmem : I0 x∈esU := sel_of N e upperV x hx hb hnp hpi (by simp [upperV]; omega)
          (by simp [upperV]; omega)
        have this : labAt lu (I0 x).1=labAt lu (I0 x).2 := stable_adj hsU _ _ (Or.inl hmem)
        simp only [φ,iteT (show (I0 x).1<561 by omega),iteT hu]; exact this
      · have hmem : I0 x∈esL := sel_of N e lowerV x hx hb hnp hpi (by simp [lowerV]; omega)
          (by simp [lowerV]; omega)
        have this : labAt ll (I0 x).1=labAt ll (I0 x).2 := stable_adj hsL _ _ (Or.inl hmem)
        simp only [φ,iteF (show ¬(I0 x).1<561 by omega),iteF (show ¬(I0 x).2<561 by omega),rimFor]
        rw [this]
    · obtain ⟨h1,h2'⟩ := hrim hri
      obtain ⟨a,ha,hea⟩ := (isRimB_iff _).mp hri
      have hra := rimIdx_of N a x hx hea
      have hup : upperRim a=(I0 x).1 := by simp only [upperRim]; rw [hra,locEnds_nonport N x hx hnp]
      have hlow : lowerRim N a=(I0 x).2 := by unfold lowerRim; rw [hra,locEnds_nonport N x hx hnp]
      -- the rim found for the lower end is `a`
      have hfind : rimFor (I0 x).2=a := by
        simp only [rimFor]
        cases hf : (List.range 6).find? (fun a' => labAt ll (lowerRim N a')==labAt ll (I0 x).2) with
        | none =>
          rw [List.find?_eq_none] at hf
          exact absurd (by rw [hlow]; simp) (hf a (List.mem_range.mpr ha))
        | some a' =>
          have hpa' := List.find?_some hf
          have hma' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [beq_iff_eq] at hpa'
          simp only [Option.getD_some]
          -- D6 uniqueness at the root `labAt ll (I0 x).2`
          have hroot : labAt ll (I0 x).2∈roots 1797 lowerV ll := by
            rw [mem_roots]
            have hin := reach_inside (V := lowerV) (fun p hp => by
              obtain ⟨_,_,_,_,_,rfl,h3,h4⟩ := sel_nonport N e lowerV p hp; exact ⟨h3,h4⟩) (hiL (I0 x).2)
            have hlv : lowerV (labAt ll (I0 x).2)=true := by
              rcases hin with h|h
              · rw [←h]; simp [lowerV]; omega
              · exact h
            simp only [lowerV,Bool.and_eq_true,decide_eq_true_eq] at hlv
            exact ⟨hlv.2,by simp [lowerV]; omega,label_idem hiL hsL _⟩
          have h1' := List.all_eq_true.mp hR _ hroot
          simp only [beq_iff_eq] at h1'
          obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp h1'
          have hm1 : a∈(List.range 6).filter (fun a'' => labAt ll (lowerRim N a'')==labAt ll (I0 x).2) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr ha,by rw [hlow]; simp⟩
          have hm2 : a'∈(List.range 6).filter (fun a'' => labAt ll (lowerRim N a'')==labAt ll (I0 x).2) := by
            rw [List.mem_filter]; exact ⟨List.mem_range.mpr hma',by simp [hpa']⟩
          rw [hz] at hm1 hm2
          simp only [List.mem_singleton] at hm1 hm2
          rw [hm1,hm2]
      simp only [φ,iteT (show (I0 x).1<561 by omega),iteF (show ¬(I0 x).2<561 by omega)]
      rw [hfind,hup]
  have hφ : ∀ u v, Adj esA u v → φ u=φ v := by
    intro u v huv
    rcases huv with h|h
    · exact hφpair _ h
    · exact (hφpair _ h).symm
  -- port faces: distinct in the full forest
  have hpoU : ∀ c, c<3 → φ (poFace N c)=labAt lu (poFace N c) := by
    intro c hc; simp only [φ]; rw [iteT (by rw [hpo c hc]; exact port_faces_upper c hc)]
  have hdist : ∀ c d, c<3 → d<3 → c≠d → labAt la (poFace N c)≠labAt la (poFace N d) := by
    intro c d hc hd hcd heq
    have hr := reach_of_label hiA heq
    have := reach_label φ hφ hr
    rw [hpoU c hc,hpoU d hd] at this
    have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
    have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases hc' with rfl|rfl|rfl <;> rcases hd' with rfl|rfl|rfl
    · exact hcd rfl
    · exact hu01 this
    · exact hu02 this
    · exact hu01 this.symm
    · exact hcd rfl
    · exact hu12 this
    · exact hu02 this.symm
    · exact hu12 this.symm
    · exact hcd rfl
  -- every label of the full forest is the label of a port face
  have hinA : ∀ q, q<1797 → labAt la q∈roots 1797 allV la := by
    intro q hq
    rw [mem_roots]
    have hin := reach_inside (V := allV) (fun p hp => by
      obtain ⟨_,_,_,_,_,rfl,h3,h4⟩ := sel_nonport N e allV p hp; exact ⟨h3,h4⟩) (hiA q)
    have hav : allV (labAt la q)=true := by
      rcases hin with h|h
      · rw [←h]; simp [allV]; exact hq
      · exact h
    simp only [allV,decide_eq_true_eq] at hav
    exact ⟨hav,by simp [allV]; exact hav,label_idem hiA hsA _⟩
  have hpoA : ∀ c, c<3 → poFace N c<1797 := by
    intro c hc; rw [hpo c hc]; have := port_faces_upper c hc; omega
  have hcover : ∀ q, q<1797 → labAt la q=labAt la (poFace N 0) ∨ labAt la q=labAt la (poFace N 1) ∨
      labAt la q=labAt la (poFace N 2) :=
    fun q hq => three_exhaust _ hrA (roots_nodup _ _ _) _ _ _
      (hinA _ (hpoA 0 (by decide))) (hinA _ (hpoA 1 (by decide))) (hinA _ (hpoA 2 (by decide)))
      (hdist 0 1 (by decide) (by decide) (by decide)) (hdist 0 2 (by decide) (by decide) (by decide))
      (hdist 1 2 (by decide) (by decide) (by decide)) _ (hinA q hq)
  -- the component labelling
  let cl : Nat → Nat := fun q =>
    if labAt la q=labAt la (poFace N 0) then 0 else if labAt la q=labAt la (poFace N 1) then 1 else 2
  have hcl : ∀ q, q<1797 → cl q<3 ∧ labAt la q=labAt la (poFace N (cl q)) := by
    intro q hq
    simp only [cl]
    rcases hcover q hq with h|h|h
    · rw [iteT h]; exact ⟨by decide,h⟩
    · by_cases h0 : labAt la q=labAt la (poFace N 0)
      · rw [iteT h0]; exact ⟨by decide,h0⟩
      · rw [iteF h0,iteT h]; exact ⟨by decide,h⟩
    · by_cases h0 : labAt la q=labAt la (poFace N 0)
      · rw [iteT h0]; exact ⟨by decide,h0⟩
      · by_cases h1 : labAt la q=labAt la (poFace N 1)
        · rw [iteF h0,iteT h1]; exact ⟨by decide,h1⟩
        · rw [iteF h0,iteF h1]; exact ⟨by decide,h⟩
  have hclport : ∀ c, c<3 → cl (poFace N c)=c := by
    intro c hc
    simp only [cl]
    have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases hc' with rfl|rfl|rfl
    · rw [iteT rfl]
    · rw [iteF (hdist 1 0 (by decide) (by decide) (by decide)),iteT rfl]
    · rw [iteF (hdist 2 0 (by decide) (by decide) (by decide)),
        iteF (hdist 2 1 (by decide) (by decide) (by decide))]
  -- reachability transported to global face numbers
  have hlift : ∀ u v, Reach (Adj esA) u v →
      Reach (InnerAdj 2697 (extEnds N) (port N) e) (u+(2*N+1)) (v+(2*N+1)) := by
    intro u v hr
    apply reach_image (fun q => q+(2*N+1)) _ hr
    intro a b hab
    left
    have key : ∀ p, p∈esA → InnerAdj 2697 (extEnds N) (port N) e (p.1+(2*N+1)) (p.2+(2*N+1)) := by
      intro p hp
      obtain ⟨x,hx,hb,hnp,hpi,rfl,_,_⟩ := sel_nonport N e allV p hp
      refine ⟨x,hx,hb,isPortIdx_false N hpi,?_⟩
      rw [extEnds_nonport N x hx hnp]; left; exact ⟨rfl,rfl⟩
    rcases hab with h|h
    · exact key _ h
    · obtain ⟨y,hy,hyb,hyp,hj⟩ := key _ h
      exact ⟨y,hy,hyb,hyp,joins_symm hj⟩
  -- assemble
  refine ⟨hlen,fun c hc => ?_,hcount,fun q => cl (q-(2*N+1)),?_,fun c hc => ?_,fun q h1 h2 => ?_⟩
  · have hr := List.all_eq_true.mp hD1 _ (required_ports c hc)
    unfold bitEdge at hr
    rw [portEdge_shift] at hr
    exact hr
  · intro x hx hb hne
    have hnp := nonport_of_ne N x hx hne
    have hmem : I0 x∈esA := by
      obtain ⟨_,_,hr⟩ := inc_spec x hx
      rcases hr with ⟨h,_⟩|⟨_,_,h2,_⟩
      · rw [hnp] at h; exact absurd h (by decide)
      · exact sel_of N e allV x hx hb hnp (isPortIdx_of_ne N hne) (by simp [allV]; omega)
          (by simp [allV]; omega)
    rw [extEnds_nonport N x hx hnp]
    simp only [Nat.add_sub_cancel]
    have hst : labAt la (I0 x).1=labAt la (I0 x).2 := stable_adj hsA _ _ (Or.inl hmem)
    simp only [cl]
    rw [hst]
  · simp only
    rw [portOuter_eq N hN c hc,Nat.add_sub_cancel,←hpo c hc]
    exact hclport c hc
  · simp only
    obtain ⟨h3,hl⟩ := hcl (q-(2*N+1)) (by omega)
    refine ⟨h3,?_⟩
    rw [portOuter_eq N hN _ h3,←hpo _ h3]
    have hr := reach_of_label hiA hl.symm
    have := hlift _ _ hr
    rwa [show q-(2*N+1)+(2*N+1)=q by omega] at this


end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.decode_iff_beforeD2
#print axioms ConvexUnfolding.SectionJ.Registered.decodedForest_beforeD2
