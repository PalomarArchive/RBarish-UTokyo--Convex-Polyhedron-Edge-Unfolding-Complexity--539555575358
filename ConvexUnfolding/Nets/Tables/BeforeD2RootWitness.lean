module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCrosscut
public import ConvexUnfolding.Nets.Tables.BeforeD2RootStar
public import ConvexUnfolding.Nets.Tables.BeforeD2RootUpperField
public import ConvexUnfolding.Nets.Tables.BeforeD2RootSides
public import ConvexUnfolding.Nets.Tables.BeforeD2RootScore
public import ConvexUnfolding.Nets.Tables.BeforeD2RootRejection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# An actual root witness from its curvature-mass and finite-height side budget
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.RootHelpers
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.AllMaskCount ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

/-- Curvature bound and side scale for the very same first-order field and its descendant set. -/
def rootScaleBudget (x mask : W) (o : BinarySourceAssembly.Output) (U : Nat → Fin 3 → Point Rat)
    (S : List Nat) : Prop :=
  let N := srcN x
  let R := 16*power (bitLength (1799+2*N))
  let C := CT.C5 Ext.coeffHeight x o 4 R ((Labels.recordInput x mask).length-1)
  let μ := SourcePlacementInputs.nu/(srcT x : Rat)/64
  let P := Ext.refP o
  let u := treeVertexField x mask U
  let lf := fun a b => Labels.faceInTree x mask (ST.lfR N a b)
  ∃ Fb lam : Rat, 1≤Fb ∧ 0<lam ∧ lam<1/2 ∧ C<lam*(1/power 150) ∧
    lam*(1536*Fb)≤μ ∧ lsum S (fun z => kap P u lf z (ST.nbAll N z))≤24*Fb

/-- Uniform scale availability for upper and source field data from this mask. -/
def RootBudgetFor (x mask : W) : Prop :=
  ∀ (o : BinarySourceAssembly.Output), Con.reference Ext.coeffHeight x=some o →
      ∀ (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat),
      (∀ f, f≤2*srcN x → ∀ k : Fin 3, Labels.recordLabel x mask
        (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k) →
      FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
        (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0 (sourceCornerField x mask ord U) →
      UpperStrain (srcN x) (Ext.refP o) (Ext.refH o)
        (fun q => treeVertexField x mask U (exteriorTreeFace x mask q)) →
      ∀ (S : List Nat), S.Nodup → (∀ z∈S, ST.Dom (srcN x) z) → rootScaleBudget x mask o U S

theorem actual_root_witness (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hck : check (Labels.mesh x) mask=true)
    (h3 : ThreeRootCut (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (hd : DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) mask))
    (owner : List Nat) (ho : IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) owner)
    (c : Nat) (hc : c=0 ∨ c=1 ∨ c=2)
    (hbad : forbiddenMaskRoot x mask (owner.map (fun v => v==c)) owner c)
    (budget : RootBudgetFor x mask) :
    CT.RootDataT (srcN x) mask c (Labels.mesh x) := by
  let N := srcN x
  let T := srcT x
  let H := Ext.coeffHeight
  let L := compressionBits (H x)
  let e := extPart 2697 (extPos N) mask
  let K := MC.Kmask N mask
  let lf := fun a b => Labels.faceInTree x mask (ST.lfR N a b)
  let nb := ST.nbAll N
  have hcc : c<3 := by omega
  have hr := (RT.valid_of_check _ _ hck).2
  have hpatch := (source_patch_duality N _ h3.1).mpr h3
  obtain ⟨y,hKy,hroot,hy⟩ := actual_root_crosscut x src hx mask hck owner h3 ho hd c hc
  let S := RM.descList K c y (285+N)
  obtain ⟨hSn,hSd,_⟩ := beforeD2_root_source_list N mask owner c y hc h3 ho hd hKy hroot.1 hroot.2.1
  obtain ⟨_,hclass⟩ := beforeD2_root_descendants N mask owner c y hc h3 ho hd hKy hroot.1 hroot.2.1
  have shape (z : Nat) (hz : z∈S) : z=c ∨ MC.Src N z ∨ z=L43.baseOf c ∨ G4.isHelper (G4.guardOf c) z=true := by
    rcases hclass z ((hSd z).mp hz) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have bounds := fun z hz => root_shape_bounds N c hc z (shape z hz)
  have dom (z : Nat) (hz : z∈S) : ST.Dom N z := by
    rcases bounds z hz with h | h | h
    · exact Or.inl (by rw [h]; exact hcc)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨o,href,_⟩ := Con.construct_spec x src hx L (1/power (reliefExponent (H x)))
  have href' : Con.reference H x=some o := href
  have ws := (Con.source_link x src hx L _ o href).2.2.2.1
  have bad : forbiddenRoot N T o.compiled.weights owner c S := by
    rw [ws]
    rcases hbad with h | ⟨h01,hn,hp⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h01,fun hm => retained_baseline_not_desc N mask c y hc hroot.1 hn
        ((hSd _).mp hm),hp⟩)
    · exact Or.inr (Or.inr h)
  obtain ⟨Bod,Lay,U,ord,_,_,hB,hLay,hU,hcor,_,_,_,_,_,hord,hflat,_,hs⟩ :=
    source_frame_full_data x src hx o href' mask hr hpatch
  obtain ⟨ordE,hE⟩ := exterior_record_orders x src hx mask hr
  let u := treeVertexField x mask U
  have h0 := hflat 0 (by omega)
  have hplace := upper_corner_beforeD2 x src hx mask hr o href' Lay hLay hpatch ord ordE hord hE e rfl hd h0
  have he : UpperStrain N (Ext.refP o) (Ext.refH o) (fun f => u (exteriorTreeFace x mask f)) := by
    intro f hf a b
    have h := upper_literal_strain_beforeD2 x src hx mask hr o href' Lay hLay hpatch ord ordE hord hE
      e rfl hd h0 U hU.2 f hf a b
    simpa only [upper_label_corners (srcN x) f (by omega)] using h
  obtain ⟨Fb,lam,hF,hl0,hlhalf,hC,hlmu,hmass⟩ := budget o href' ord U hord hs he S hSn dom
  let R := 16*power (bitLength (1799+2*N))
  let C := CT.C5 H x o 4 R ((Labels.recordInput x mask).length-1)
  let Γ := CT.G H x o
  let μ := SourcePlacementInputs.nu/(T : Rat)/64
  obtain ⟨s,t,hleft,hright,hne,sp,tp,A,B,D,E,AU,BU,DU,EU,ccwL,ccwR,L1,L2,R1,R2⟩ :=
    actual_root_cut_sides x src hx mask hr o href' Bod Lay U ordE hE hplace C Γ lam hl0 hlhalf hC hcor c y hc hy
  have hscore := actual_root_score x src hx mask hr o href' ord U hord hs he owner ho c y hc hy S hSn hSd shape bad
  have hn : 0<N := Val.srcN_pos x src hx
  have ht : 0<T := ReliefSelection.Programs.srcT_pos hx
  let p := schedP H x o
  have hG : 2*Γ < μ := FR.gamma_mu (gammaExponent p) N T
    (by have := (HSchedule.gamma_lines p (show p.marginLossBits=2 from rfl)).2.2.2.2; omega) hn ht
  have hμ : 0<μ := Scores.div_pos' (Scores.div_pos' (by
    unfold SourcePlacementInputs.nu; decide +kernel) (Rat.natCast_pos.mpr ht)) (by decide)
  obtain ⟨hy0,hy1,hyn,_,hlen,hsq,_⟩ := candidate_geometry N c y hc hy
  rw [←RG4.refP_pt H x src hx o href' y (by omega),←RG4.refP_pt H x src hx o href' c (by omega)] at hlen hsq
  refine ⟨y,hKy,hroot,Bod,Lay,U,4,C,Γ,⟨hB,hcor⟩,μ,Fb,S,Ext.refP o,u,lf,nb,lam,s,t,
    hμ,hF,hG,hSn,hSd,?_,?_,?_,hyn,root_star_glue x src hx mask hck U hU.1 S dom,
    root_internal_compat x src hx mask hr o href' ord U hord hs he S c hcc bounds,
    Rat.ne_of_gt hlen,hsq,hleft,hright,hne,sp,tp,A,B,D,E,AU,BU,DU,EU,hl0,by grind,hlmu,
    by decide,ccwL,ccwR,L1,L2,R1,R2,fun _ => Rat.le_of_lt hscore,hmass⟩
  · exact fun z hz => (ST.disk_cyc N z hn (dom z hz)).1
  · intro z hz p hp
    exact congrArg (Labels.faceInTree x mask) ((ST.disk_cyc N z hn (dom z hz)).2 p hp)
  · exact fun z hz w hw edge => ST.disk_sym N z w hn (dom z hz) (dom w hw) edge

end
end ConvexUnfolding.SectionK.RootCutGeometry

#print axioms ConvexUnfolding.SectionK.RootCutGeometry.actual_root_witness
