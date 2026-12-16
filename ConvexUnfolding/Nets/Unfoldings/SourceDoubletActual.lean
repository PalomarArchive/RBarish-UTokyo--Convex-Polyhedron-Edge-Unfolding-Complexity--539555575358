module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeActual
public import ConvexUnfolding.Nets.Unfoldings.SourceDoubletRow
public import ConvexUnfolding.Nets.Unfoldings.SourceStarGlue
public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual jump at the common vertex of adjacent source levels
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionC.SourcePlacementInputs ConvexUnfolding.SectionC.SourceCurvatureMargin
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
noncomputable section

theorem actual_doublet (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (U : Nat → Fin 3 → Point Rat) (ord : Nat → Order) (s t : Triangle Rat)
    (i r : Nat) (hi : i<srcN x) (hr : r<2) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let V := sourceFrameField s t x M ord U
    let u := sourceU N V
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) U →
    (∀ f, f≤2*N → ∀ k : Fin 3, Labels.recordLabel x M (Labels.faceInTree x M f) ((ord f).index k)=
      SourceFlat.label N f k) →
    FieldStrain (2*N+1) (SourceFlat.face N (refP o)) (fun f k => refH o (SourceFlat.label N f k)) 0 V →
    bit (BE.SW N M) (3*i+1+r)=false → bit (BE.SW N M) (3*i)=false →
    rowGap x≤rootSign r*det (sub (refP o (285+i)) (refP o r))
      (sub (u (sideFace N r i) (285+i)) (u (sideFace N r (i+1)) (285+i))) := by
  intro N M I V u hglu hord hstrain cut rung
  obtain ⟨ss,hlen,hN,hw⟩ := actual_forward_word x src e σ β hf
  have hroute := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  let P := refP o
  let T := srcT x
  let L := compressionBits (coeffHeight x)
  let rest : Nat → Nat → Nat := fun _ _ => 0
  have hn := Val.srcN_pos x src hf.1
  obtain ⟨_,_,hno,hto,_,ht,_,_⟩ := reference_source_data coeffHeight x src hf.1 o href
  rw [hto] at ht
  obtain ⟨h0,h1,_⟩ := SourceFlat.reference_roots coeffHeight x src hf.1 o href
  have hp : P r=rootPoint r := by
    have hh : r=0 ∨ r=1 := by omega
    rcases hh with rfl|rfl
    · exact h0
    · exact h1
  let q := sub (P (285+i)) (P r)
  change i<N at hi
  have he : rootSign r*det q (sub (u (sideFace N r i) (285+i)) (u (sideFace N r (i+1)) (285+i)))=
      det q (sub (u (DS.lfP N rest r (285+i)) (285+i)) (u (DS.lfP N rest (285+i) r) (285+i))) := by
    have hh : r=0 ∨ r=1 := by omega
    rcases hh with rfl|rfl
    · simp only [sideFace,rootSign,hi,ite_true,Nat.add_zero,DS.sf1 N rest i hi,DS.sf3 N rest i hi,Rat.one_mul]
    · simp only [sideFace,rootSign,hi,ite_true,show ¬(1:Nat)=0 by decide,ite_false,DS.sf2 N rest i hi,
        DS.sf4 N rest i hi,sub,det]
      grind
  change rowGap x≤rootSign r*det q _
  rw [he]
  apply doublet_row (rowGapExponent (coeffHeight x)) L N T hn ht M ss β hlen hN hw i r hi hr cut rung P u rest hp
  · intro j hj
    have hj' : j<o.compiled.weights.length := by rw [hno]; exact hj
    have he := SPos.refP_source coeffHeight x src hf.1 o href j hj'
    rw [hno,hto] at he
    exact he
  · intro j hj
    exact reference_source_hkappa coeffHeight x src hf.1 o href V hstrain rest j hj
  · intro j hj w hwb
    obtain ⟨j0,j1,k0,k1,_,_,ha,hd,hc,he⟩ := source_neighbor_corners N rest j hj w hwb
    obtain ⟨hleft,hright⟩ := DS.lfP_src_face N rest j hj w hwb
    have hnd (f : Nat) (h : f≤2*N) : Nondegenerate (SourceFlat.face N P f) := Rat.ne_of_gt
      (SourceFlat.reference_source_positive coeffHeight x src hf.1 o href f h)
    exact CT.edgeCompat_of_strain (2*N+1) (SourceFlat.face N P) (SourceFlat.label N) V P (refH o)
      (DS.lfP N rest) hstrain (fun f _ k => SourceFlat.corner_face N P f k)
      (fun f h => source_labels_distinct N hn f (by omega))
      (285+j) w j0 j1 k0 k1 (by omega) (by omega) ha hd hc he (source_neighbor_sq N P hnd rest j hj w hwb)
  · intro j hj w hwb hk
    exact source_star_field_glue x src hf.1 M hroute U hglu ord hord s t rest j hj w hwb hk

#print axioms actual_doublet
end
end ConvexUnfolding.SectionK.SourceSpokes
