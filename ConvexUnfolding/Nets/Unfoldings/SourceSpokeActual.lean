module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeWalk
public import ConvexUnfolding.Nets.Unfoldings.SourceStarGlue
public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source root row reserves for the actual forward mask and field

The word comes from the same decoded forward solution. The cut increments
are the curvature of its pulled-back source field, as scanned by the
constructor, and retained spokes use its genuine geometric hinge gluing.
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

theorem actual_forward_word (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) :
    ∃ ss, β.length=ss.length ∧ srcN x=3*ss.length ∧
      BE.SW (srcN x) (FwdC.fwd (Labels.mesh x) x e σ β)=srcWord ss β := by
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hf
  obtain ⟨hw,_⟩ := compiled_facts hx
  obtain ⟨ss,hss,hσ⟩ := padded_representation hx σ (hσl.trans hw.symm) hσt
  have hrec : recover σ=ss := by rw [hσ,recover_liftBits]
  have hbs : β.length=ss.length := hβ.trans hss.symm
  have en : srcN x=3*ss.length := by rw [srcN_of_parse hx,hss]
  have hl : LabelPartition (Labels.mesh x).edges.length 2697 (3*srcN x)
      (extPos (srcN x)) (srcPos (srcN x)) (posLabel (srcN x)) := by
    rw [(Labels.body_valid x src hx).2.2]
    exact label_partition _
  have he := srcPart_glue hl e (srcWord (recover σ) β)
    (by rw [hrec,en,srcWord_length ss β hbs]; omega)
  refine ⟨ss,hbs,en,?_⟩
  change BE.SW (srcN x) (FwdC.fwd (Labels.mesh x) x e σ β)=srcWord (recover σ) β at he
  rwa [hrec] at he

theorem actual_root_walk (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (U : Nat → Fin 3 → Point Rat) (ord : Nat → Order) (s t : Triangle Rat)
    (r a b : Nat) (hr : r<2) (hab : a≤b) (hb : b≤srcN x) (y : Rat) (hy : 0<y) :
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
    (∀ k, a≤k → k<b → bit (BE.SW N M) (3*k+1+r)=true) ∨
      halfMass (srcT x)/4≤rootSign r*det (sub (1/2,y) (refP o r))
        (sub (u (sideFace N r a) r) (u (sideFace N r b) r)) := by
  intro N M I V u hglu hord hstrain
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
  have hm : 0<halfMass T := by
    unfold halfMass
    rw [Rat.div_def]
    exact Rat.mul_pos nu_positive (Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr ht)))
  apply walk_rows N r hr _ u rest (fun i => bit (BE.SW N M) (3*i+1+r)) (halfMass T/4) (by grind) ?_ a b hab hb
  intro i hi
  apply packet_row N M ss β hlen hN hw i r hi hr P u rest (halfMass T) y hm hy hp
  · intro j hj
    have hj' : j<o.compiled.weights.length := by rw [hno]; exact hj
    have he := SPos.refP_source coeffHeight x src hf.1 o href j hj'
    rw [hno,hto] at he
    exact ⟨literalSourceY N T L j,by rw [literalSourceY_eq]; exact (sourceY_bounds _ _ _ _ hn ht hj).1,he⟩
  · intro j hj
    exact Rat.le_of_lt (reference_source_hkappa coeffHeight x src hf.1 o href V hstrain rest j hj)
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

#print axioms actual_root_walk
end
end ConvexUnfolding.SectionK.SourceSpokes
